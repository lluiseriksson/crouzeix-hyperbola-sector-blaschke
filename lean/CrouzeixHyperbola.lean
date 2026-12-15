/-!
# Algebraic Core Formalization (Lean 4.36.0, Init-only, Constructive)

Formalizes the universally quantified algebraic identities underlying Theorems 1 to 4
and the exact `Z[sqrt(3), i]` 4x4 witness norm inequality at `alpha = pi/6` (Theorem 4(a)) for:
  "All-Dimension Degree-One Blaschke Bounds, Resolution of Crouzeix's Hyperbola
   Problem at alpha = pi/4 and d = 2, and Strict 4x4 Sector Separation Beyond 2*pi/13"
  Author: Lluis Eriksson

Zero external dependencies (Init-only); axioms strictly subseteq `{propext, Quot.sound}`
(no Classical.choice, no proof gaps, no kernel-bypassing reduction).
-/

namespace CrouzeixHyperbola

/-! ## Constructive Structurally-Recursive Polynomial Normalizer over `Int` -/

inductive PolyExpr where
  | const : Int → PolyExpr
  | var   : Nat → PolyExpr
  | add   : PolyExpr → PolyExpr → PolyExpr
  | sub   : PolyExpr → PolyExpr → PolyExpr
  | neg   : PolyExpr → PolyExpr
  | mul   : PolyExpr → PolyExpr → PolyExpr
  deriving Repr

def PolyExpr.eval (env : Nat → Int) : PolyExpr → Int
  | .const c   => c
  | .var i     => env i
  | .add a b   => a.eval env + b.eval env
  | .sub a b   => a.eval env - b.eval env
  | .neg a     => -(a.eval env)
  | .mul a b   => a.eval env * b.eval env

abbrev Monom := List Nat
abbrev PolyNorm := List (Monom × Int)

def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | v :: vs => env v * evalMonom env vs

def evalNorm (env : Nat → Int) : PolyNorm → Int
  | [] => 0
  | (m, c) :: rest => c * evalMonom env m + evalNorm env rest

def cmpList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if y < x then .gt else cmpList xs ys

theorem cmpList_eq_iff (m1 m2 : List Nat) : cmpList m1 m2 = .eq → m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons a as ih =>
    cases m2 with
    | nil => intro h; cases h
    | cons b bs =>
      intro h
      simp only [cmpList] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i h1 h2
          have hab : a = b := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
          subst hab
          exact congrArg (List.cons a) (ih bs h)

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertMonom x ys

theorem evalMonom_insert (env : Nat → Int) (x : Nat) (m : Monom) :
    evalMonom env (insertMonom x m) = env x * evalMonom env m := by
  induction m with
  | nil => simp [insertMonom, evalMonom]
  | cons y ys ih =>
    simp only [insertMonom]
    split
    · simp [evalMonom]
    · simp only [evalMonom, ih]; ac_rfl

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertMonom x (mergeMonom xs ys)

theorem evalMonom_merge (env : Nat → Int) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom]
  | cons x xs ih =>
    simp only [mergeMonom, evalMonom_insert, evalMonom, ih]; ac_rfl

/-- Purely constructive `Int` equality & ordering on constructors (zero `Classical.choice`). -/
def intIsZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

theorem intIsZero_eq_true {c : Int} : intIsZero c = true → c = 0 := by
  cases c with
  | ofNat n => cases n <;> intro h <;> first | rfl | cases h
  | negSucc _ => intro h; cases h

def intEqBool : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

theorem intEqBool_eq_true {a b : Int} : intEqBool a b = true → a = b := by
  cases a <;> cases b <;> intro h <;> simp [intEqBool] at h
  · exact congrArg Int.ofNat h
  · exact congrArg Int.negSucc h

def monomEqBool : Monom → Monom → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && monomEqBool xs ys
  | _, _ => false

theorem monomEqBool_eq_true {m1 m2 : Monom} : monomEqBool m1 m2 = true → m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 <;> intro h <;> first | rfl | cases h
  | cons x xs ih =>
    cases m2 with
    | nil => intro h; cases h
    | cons y ys =>
      intro h
      simp only [monomEqBool, Bool.and_eq_true] at h
      have hxy : x = y := Nat.eq_of_beq_eq_true h.1
      subst hxy
      exact congrArg (List.cons x) (ih h.2)

def polyNormEqBool : PolyNorm → PolyNorm → Bool
  | [], [] => true
  | (m1, c1) :: ps, (m2, c2) :: qs => monomEqBool m1 m2 && intEqBool c1 c2 && polyNormEqBool ps qs
  | _, _ => false

theorem polyNormEqBool_eq_true {p q : PolyNorm} : polyNormEqBool p q = true → p = q := by
  induction p generalizing q with
  | nil => cases q <;> intro h <;> first | rfl | cases h
  | cons mc1 ps ih =>
    rcases mc1 with ⟨m1, c1⟩
    cases q with
    | nil => intro h; cases h
    | cons mc2 qs =>
      rcases mc2 with ⟨m2, c2⟩
      intro h
      simp only [polyNormEqBool, Bool.and_eq_true] at h
      have hm : m1 = m2 := monomEqBool_eq_true h.1.1
      have hc : c1 = c2 := intEqBool_eq_true h.1.2
      subst hm; subst hc
      exact congrArg (List.cons (m1, c1)) (ih h.2)

def insertTerm (m : Monom) (c : Int) : PolyNorm → PolyNorm
  | [] => if intIsZero c then [] else [(m, c)]
  | (m2, c2) :: qs =>
    match cmpList m m2 with
    | .lt => if intIsZero c then (m2, c2) :: qs else (m, c) :: (m2, c2) :: qs
    | .gt => (m2, c2) :: insertTerm m c qs
    | .eq => let s := c + c2; if intIsZero s then qs else (m, s) :: qs

theorem evalNorm_insertTerm (env : Nat → Int) (m : Monom) (c : Int) (q : PolyNorm) :
    evalNorm env (insertTerm m c q) = c * evalMonom env m + evalNorm env q := by
  induction q with
  | nil =>
    simp only [insertTerm]
    cases hz : intIsZero c
    · simp only [Bool.false_eq_true, ite_false, evalNorm, Int.add_zero]
    · simp only [ite_true, evalNorm, Int.add_zero]
      rw [intIsZero_eq_true hz, Int.zero_mul]
  | cons mc2 qs ih =>
    rcases mc2 with ⟨m2, c2⟩
    simp only [insertTerm]
    cases hcmp : cmpList m m2 with
    | lt =>
      simp only []
      cases hz : intIsZero c
      · simp only [Bool.false_eq_true, ite_false, evalNorm]
      · simp only [ite_true, evalNorm]
        rw [intIsZero_eq_true hz, Int.zero_mul, Int.zero_add]
    | gt =>
      simp only [evalNorm, ih]; ac_rfl
    | eq =>
      have hm : m = m2 := cmpList_eq_iff m m2 hcmp
      subst hm
      simp only []
      cases hz : intIsZero (c + c2)
      · simp only [Bool.false_eq_true, ite_false, evalNorm, Int.add_mul]; ac_rfl
      · simp only [ite_true, evalNorm]
        have hc : c + c2 = 0 := intIsZero_eq_true hz
        have hmul : c * evalMonom env m + c2 * evalMonom env m = 0 := by
          rw [← Int.add_mul, hc, Int.zero_mul]
        calc evalNorm env qs
            = 0 + evalNorm env qs := (Int.zero_add _).symm
          _ = (c * evalMonom env m + c2 * evalMonom env m) + evalNorm env qs := by rw [hmul]
          _ = c * evalMonom env m + (c2 * evalMonom env m + evalNorm env qs) := by ac_rfl

def addNorm : PolyNorm → PolyNorm → PolyNorm
  | [], q => q
  | (m, c) :: ps, q => insertTerm m c (addNorm ps q)

theorem evalNorm_add (env : Nat → Int) (p q : PolyNorm) :
    evalNorm env (addNorm p q) = evalNorm env p + evalNorm env q := by
  induction p with
  | nil => simp [addNorm, evalNorm]
  | cons mc ps ih =>
    rcases mc with ⟨m, c⟩
    simp only [addNorm, evalNorm_insertTerm, evalNorm, ih]; ac_rfl

def negNorm : PolyNorm → PolyNorm
  | [] => []
  | (m, c) :: ps => (m, -c) :: negNorm ps

theorem evalNorm_neg (env : Nat → Int) (p : PolyNorm) :
    evalNorm env (negNorm p) = -(evalNorm env p) := by
  induction p with
  | nil => simp [negNorm, evalNorm]
  | cons mc ps ih =>
    rcases mc with ⟨m, c⟩
    simp only [negNorm, evalNorm, ih, Int.neg_mul, Int.neg_add]

def scaleTermNorm (m : Monom) (c : Int) : PolyNorm → PolyNorm
  | [] => []
  | (m2, c2) :: qs => insertTerm (mergeMonom m m2) (c * c2) (scaleTermNorm m c qs)

theorem evalNorm_scaleTerm (env : Nat → Int) (m : Monom) (c : Int) (q : PolyNorm) :
    evalNorm env (scaleTermNorm m c q) = (c * evalMonom env m) * evalNorm env q := by
  induction q with
  | nil => simp [scaleTermNorm, evalNorm]
  | cons mc2 qs ih =>
    rcases mc2 with ⟨m2, c2⟩
    simp only [scaleTermNorm, evalNorm_insertTerm, evalMonom_merge, evalNorm, ih, Int.mul_add]
    congr 1; ac_rfl

def mulNorm : PolyNorm → PolyNorm → PolyNorm
  | [], _ => []
  | (m, c) :: ps, q => addNorm (scaleTermNorm m c q) (mulNorm ps q)

theorem evalNorm_mul (env : Nat → Int) (p q : PolyNorm) :
    evalNorm env (mulNorm p q) = evalNorm env p * evalNorm env q := by
  induction p with
  | nil => simp [mulNorm, evalNorm]
  | cons mc ps ih =>
    rcases mc with ⟨m, c⟩
    simp only [mulNorm, evalNorm]
    rw [evalNorm_add, evalNorm_scaleTerm, ih, Int.add_mul]

def normExpr : PolyExpr → PolyNorm
  | .const c => if intIsZero c then [] else [([], c)]
  | .var i   => [([i], 1)]
  | .add a b => addNorm (normExpr a) (normExpr b)
  | .sub a b => addNorm (normExpr a) (negNorm (normExpr b))
  | .neg a   => negNorm (normExpr a)
  | .mul a b => mulNorm (normExpr a) (normExpr b)

theorem evalNorm_normExpr (env : Nat → Int) (e : PolyExpr) :
    evalNorm env (normExpr e) = e.eval env := by
  induction e with
  | const c =>
    simp only [normExpr, PolyExpr.eval]
    cases h : intIsZero c
    · simp only [Bool.false_eq_true, ite_false, evalNorm, evalMonom, Int.mul_one, Int.add_zero]
    · simp only [ite_true, evalNorm]
      exact (intIsZero_eq_true h).symm
  | var i => simp [normExpr, PolyExpr.eval, evalNorm, evalMonom]
  | add a b iha ihb => simp [normExpr, PolyExpr.eval, evalNorm_add, iha, ihb]
  | sub a b iha ihb => simp [normExpr, PolyExpr.eval, evalNorm_add, evalNorm_neg, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha => simp [normExpr, PolyExpr.eval, evalNorm_neg, iha]
  | mul a b iha ihb => simp [normExpr, PolyExpr.eval, evalNorm_mul, iha, ihb]

/-- Soundness via constructive Boolean equality (ZERO Classical.choice!). -/
theorem poly_eq_of_beq (env : Nat → Int) (e1 e2 : PolyExpr)
    (h : polyNormEqBool (normExpr e1) (normExpr e2) = true) : e1.eval env = e2.eval env := by
  rw [← evalNorm_normExpr env e1, ← evalNorm_normExpr env e2, polyNormEqBool_eq_true h]

def sq (e : PolyExpr) : PolyExpr := .mul e e
def cube (e : PolyExpr) : PolyExpr := .mul e (.mul e e)
def pow4 (e : PolyExpr) : PolyExpr := sq (sq e)

/-! ## Section 1: Theorem 1(a) Elliptic-Coordinate Factorization on Omega_{pi/4} -/

def Qpoly (T S : Int) : Int := T * (T + 1) + S * (T - 1)

private def eT : PolyExpr := .var 0
private def eS : PolyExpr := .var 1
private def eU : PolyExpr := .var 2
private def eV : PolyExpr := .var 3
private def eP : PolyExpr := .var 4
private def eQ : PolyExpr := .var 5
private def eF : PolyExpr := .var 6

private def eSepL : PolyExpr :=
  .sub (.mul (.add eT (.const 1)) (.add (.const 1) eS))
       (.mul (.sub (.const 1) eS) (.add (.add eT (.mul (.const 2) eS)) (.const 1)))
private def eSepR : PolyExpr := .mul (.mul (.const 2) eS) (.add eT eS)

theorem elliptic_separation_identity (T S : Int) :
    (T + 1) * (1 + S) - (1 - S) * (T + 2 * S + 1) = 2 * S * (T + S) := by
  let env : Nat → Int | 0 => T | 1 => S | _ => 0
  exact poly_eq_of_beq env eSepL eSepR rfl

private def eProdL : PolyExpr :=
  .mul (.mul (.var 0) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
       (.mul (.var 0) (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
private def eProdR : PolyExpr :=
  .mul (sq (.var 0)) (.sub (.mul (sq (.var 0)) (sq (.var 1))) (.mul (sq (.var 2)) (sq (.var 3))))

theorem elliptic_product_d1_d2 (T S u p q F : Int)
    (hu : u * u = T + 1) (hp : p * p = 1 + S)
    (hq : q * q = 1 - S) (hF : F * F = T + 2 * S + 1) :
    u * (u * p - q * F) * (u * (u * p + q * F)) = 2 * S * (T + S) * (T + 1) := by
  have h1 : u * (u * p - q * F) * (u * (u * p + q * F))
          = (u * u) * ((u * u) * (p * p) - (q * q) * (F * F)) := by
    let env : Nat → Int | 0 => u | 1 => p | 2 => q | 3 => F | _ => 0
    exact poly_eq_of_beq env eProdL eProdR rfl
  rw [h1, hu, hp, hq, hF, elliptic_separation_identity]
  ac_rfl

/-- Single-pass radical splitter. -/
def splitVar (v_idx : Nat) : Monom → Nat × Monom
  | [] => (0, [])
  | x :: xs =>
    let (k, rest) := splitVar v_idx xs
    if Nat.beq x v_idx then (k + 1, rest) else (k, x :: rest)

theorem evalMonom_splitVar (env : Nat → Int) (v_idx : Nat) (m : Monom) :
    evalMonom env m = (env v_idx ^ (splitVar v_idx m).1) * evalMonom env (splitVar v_idx m).2 := by
  induction m with
  | nil => simp [splitVar, evalMonom]
  | cons x xs ih =>
    simp only [splitVar]
    cases h : Nat.beq x v_idx
    · simp only [Bool.false_eq_true, ite_false, evalMonom, ih]; ac_rfl
    · have hx : x = v_idx := Nat.eq_of_beq_eq_true h
      subst hx
      simp only [ite_true, evalMonom, ih]
      rw [Int.pow_succ]; ac_rfl

def powPoly (rhs : PolyNorm) : Nat → PolyNorm → PolyNorm
  | 0, acc => acc
  | n + 1, acc => powPoly rhs n (mulNorm acc rhs)

theorem evalNorm_powPoly (env : Nat → Int) (rhs : PolyNorm) (n : Nat) (acc : PolyNorm) :
    evalNorm env (powPoly rhs n acc) = evalNorm env acc * (evalNorm env rhs) ^ n := by
  induction n generalizing acc with
  | zero => simp [powPoly]
  | succ n ih =>
    simp only [powPoly]
    rw [ih, evalNorm_mul, Int.pow_succ]; ac_rfl

def radSubst (v_idx : Nat) (rhs : PolyNorm) : PolyNorm → PolyNorm
  | [] => []
  | (m, c) :: rest =>
    match splitVar v_idx m with
    | (0, _) => insertTerm m c (radSubst v_idx rhs rest)
    | (1, _) => insertTerm m c (radSubst v_idx rhs rest)
    | (k, m') =>
      let base : PolyNorm := if Nat.beq (k % 2) 0 then [(m', c)] else [(insertMonom v_idx m', c)]
      addNorm (powPoly rhs (k / 2) base) (radSubst v_idx rhs rest)

theorem evalNorm_radSubst (env : Nat → Int) (v_idx : Nat) (rhs : PolyNorm)
    (hrel : env v_idx * env v_idx = evalNorm env rhs) (p : PolyNorm) :
    evalNorm env (radSubst v_idx rhs p) = evalNorm env p := by
  induction p with
  | nil => simp [radSubst, evalNorm]
  | cons mc rest ih =>
    rcases mc with ⟨m, c⟩
    simp only [radSubst]
    have hsp := evalMonom_splitVar env v_idx m
    cases hpair : splitVar v_idx m with
    | mk k m' =>
      rw [hpair] at hsp
      simp only [] at hsp
      cases k with
      | zero => simp only [evalNorm_insertTerm, evalNorm, ih]
      | succ k1 =>
        cases k1 with
        | zero => simp only [evalNorm_insertTerm, evalNorm, ih]
        | succ k2 =>
          simp only []
          rw [evalNorm_add, evalNorm_powPoly, ih]
          simp only [evalNorm]
          congr 1
          rw [hsp]
          have hsq : ∀ j : Nat, env v_idx ^ (2 * j) = (evalNorm env rhs) ^ j := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
              have hj : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
              rw [hj, Int.pow_succ, Int.pow_succ, ihj, Int.pow_succ, Int.mul_assoc, hrel]
          have hdiv : k2 + 1 + 1 = 2 * ((k2 + 1 + 1) / 2) + (k2 + 1 + 1) % 2 := by omega
          cases he2 : Nat.beq ((k2 + 1 + 1) % 2) 0
          · have hne : (k2 + 1 + 1) % 2 ≠ 0 := by
              intro h0
              have : Nat.beq ((k2 + 1 + 1) % 2) 0 = true := by rw [h0]; rfl
              rw [this] at he2; cases he2
            have ho : (k2 + 1 + 1) % 2 = 1 := by omega
            simp only [Bool.false_eq_true, ite_false, evalNorm, Int.add_zero, evalMonom_insert]
            have hpow : env v_idx ^ (k2 + 1 + 1) = evalNorm env rhs ^ ((k2 + 1 + 1) / 2) * env v_idx := by
              conv => lhs; rw [hdiv, ho]
              rw [Int.pow_succ, hsq]
            rw [hpow]; ac_rfl
          · have he : (k2 + 1 + 1) % 2 = 0 := Nat.eq_of_beq_eq_true he2
            simp only [ite_true, evalNorm, Int.add_zero]
            have hpow : env v_idx ^ (k2 + 1 + 1) = evalNorm env rhs ^ ((k2 + 1 + 1) / 2) := by
              conv => lhs; rw [hdiv, he, Nat.add_zero]
              exact hsq ((k2 + 1 + 1) / 2)
            rw [hpow]; ac_rfl

def rU : PolyNorm := [([], 1), ([0], 1)]
def rV : PolyNorm := [([], -1), ([0], 1)]
def rP : PolyNorm := [([], 1), ([1], 1)]
def rQ : PolyNorm := [([], 1), ([1], -1)]
def rF : PolyNorm := [([], 1), ([0], 1), ([1], 2)]

def reduceElliptic (p : PolyNorm) : PolyNorm :=
  radSubst 6 rF (radSubst 5 rQ (radSubst 4 rP (radSubst 3 rV (radSubst 2 rU p))))

def normElliptic : PolyExpr → PolyNorm
  | .const c => if intIsZero c then [] else [([], c)]
  | .var i   => [([i], 1)]
  | .add a b => addNorm (normElliptic a) (normElliptic b)
  | .sub a b => addNorm (normElliptic a) (negNorm (normElliptic b))
  | .neg a   => negNorm (normElliptic a)
  | .mul a b => reduceElliptic (mulNorm (normElliptic a) (normElliptic b))

theorem evalNorm_reduceElliptic (T S u v p q F : Int)
    (hu : u * u = T + 1) (hv : v * v = T - 1)
    (hp : p * p = 1 + S) (hq : q * q = 1 - S)
    (hF : F * F = T + 2 * S + 1)
    (pn : PolyNorm) :
    let env : Nat → Int
      | 0 => T | 1 => S | 2 => u | 3 => v | 4 => p | 5 => q | 6 => F | _ => 0
    evalNorm env (reduceElliptic pn) = evalNorm env pn := by
  intro env
  simp only [reduceElliptic]
  rw [evalNorm_radSubst env 6 rF (by simp [rF, evalNorm, evalMonom, env, hF]; omega)]
  rw [evalNorm_radSubst env 5 rQ (by simp [rQ, evalNorm, evalMonom, env, hq]; omega)]
  rw [evalNorm_radSubst env 4 rP (by simp [rP, evalNorm, evalMonom, env, hp])]
  rw [evalNorm_radSubst env 3 rV (by simp [rV, evalNorm, evalMonom, env, hv]; omega)]
  rw [evalNorm_radSubst env 2 rU (by simp [rU, evalNorm, evalMonom, env, hu]; omega)]

theorem evalNorm_normElliptic (T S u v p q F : Int)
    (hu : u * u = T + 1) (hv : v * v = T - 1)
    (hp : p * p = 1 + S) (hq : q * q = 1 - S)
    (hF : F * F = T + 2 * S + 1)
    (e : PolyExpr) :
    let env : Nat → Int
      | 0 => T | 1 => S | 2 => u | 3 => v | 4 => p | 5 => q | 6 => F | _ => 0
    evalNorm env (normElliptic e) = e.eval env := by
  intro env
  induction e with
  | const c =>
    simp only [normElliptic, PolyExpr.eval]
    cases h : intIsZero c
    · simp only [Bool.false_eq_true, ite_false, evalNorm, evalMonom, Int.mul_one, Int.add_zero]
    · simp only [ite_true, evalNorm]
      exact (intIsZero_eq_true h).symm
  | var i => simp [normElliptic, PolyExpr.eval, evalNorm, evalMonom]
  | add a b iha ihb => simp [normElliptic, PolyExpr.eval, evalNorm_add, iha, ihb]
  | sub a b iha ihb => simp [normElliptic, PolyExpr.eval, evalNorm_add, evalNorm_neg, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha => simp [normElliptic, PolyExpr.eval, evalNorm_neg, iha]
  | mul a b iha ihb =>
    simp only [normElliptic, PolyExpr.eval]
    rw [evalNorm_reduceElliptic T S u v p q F hu hv hp hq hF, evalNorm_mul, iha, ihb]

theorem poly_eq_elliptic_beq (T S u v p q F : Int)
    (hu : u * u = T + 1) (hv : v * v = T - 1)
    (hp : p * p = 1 + S) (hq : q * q = 1 - S)
    (hF : F * F = T + 2 * S + 1)
    (e1 e2 : PolyExpr)
    (h : polyNormEqBool (normElliptic e1) (normElliptic e2) = true) :
    let env : Nat → Int
      | 0 => T | 1 => S | 2 => u | 3 => v | 4 => p | 5 => q | 6 => F | _ => 0
    e1.eval env = e2.eval env := by
  intro env
  rw [← evalNorm_normElliptic T S u v p q F hu hv hp hq hF e1,
      ← evalNorm_normElliptic T S u v p q F hu hv hp hq hF e2, polyNormEqBool_eq_true h]

private def eQpoly : PolyExpr :=
  .add (.mul eT (.add eT (.const 1))) (.mul eS (.sub eT (.const 1)))

private def eH0r : PolyExpr := .mul (.mul (.const 2) eS) (.add (.mul eS eT) (.const 1))
private def eH0i : PolyExpr := .mul (.mul (.mul (.mul (.mul (.const 2) eS) eP) eQ) eU) eV
private def eBase12 : PolyExpr :=
  .add (.add (.add (.add (.neg (.mul (sq eS) eT)) (sq eS)) (.mul (.mul (.const 2) eS) eT)) (sq eT)) eT
private def eH1r : PolyExpr := .add eBase12 (.mul (.mul (.mul (.mul eT eF) eP) eQ) eU)
private def eH1i : PolyExpr :=
  .sub (.neg (.mul (.mul (.mul eS (.add eT (.const 1))) eF) eV))
       (.mul (.mul (.mul (.mul eS eP) eQ) eU) eV)
private def eH2r : PolyExpr := .sub eBase12 (.mul (.mul (.mul (.mul eT eF) eP) eQ) eU)
private def eH2i : PolyExpr :=
  .sub (.mul (.mul (.mul eS (.add eT (.const 1))) eF) eV)
       (.mul (.mul (.mul (.mul eS eP) eQ) eU) eV)
private def eH3r : PolyExpr := .mul (.mul (.const (-2)) eS) (.add eS eT)

private def eP1r : PolyExpr := .add (.mul eH0r eH1r) (.mul eH0i eH1i)
private def eP1i : PolyExpr := .sub (.mul eH0i eH1r) (.mul eH0r eH1i)
private def eP2r : PolyExpr := .mul eH2r eH3r
private def eP2i : PolyExpr := .mul eH2i eH3r

private def eOrthImL : PolyExpr := .sub (.mul eP1i eP2r) (.mul eP1r eP2i)
private def eOrthReL : PolyExpr := .add (.mul eP1r eP2r) (.mul eP1i eP2i)
private def eOrthReR : PolyExpr := .mul (.mul (.mul (.const (-8)) (cube eS)) (pow4 (.add eT eS))) eQpoly

set_option maxHeartbeats 800000 in
theorem elliptic_column_orthogonality
    (T S u v p q F : Int)
    (hu : u * u = T + 1) (hv : v * v = T - 1)
    (hp : p * p = 1 + S) (hq : q * q = 1 - S)
    (hF : F * F = T + 2 * S + 1) :
    let h0r := 2 * S * (S * T + 1)
    let h0i := 2 * S * p * q * u * v
    let h1r := (-(S * S * T) + S * S + 2 * S * T + T * T + T) + T * F * p * q * u
    let h1i := -(S * (T + 1) * F * v) - S * p * q * u * v
    let h2r := (-(S * S * T) + S * S + 2 * S * T + T * T + T) - T * F * p * q * u
    let h2i := S * (T + 1) * F * v - S * p * q * u * v
    let h3r := -2 * S * (S + T)
    let p1r := h0r * h1r + h0i * h1i
    let p1i := h0i * h1r - h0r * h1i
    let p2r := h2r * h3r
    let p2i := h2i * h3r
    (p1i * p2r - p1r * p2i = 0) ∧
    (p1r * p2r + p1i * p2i = -8 * (S * (S * S)) * (((T + S) * (T + S)) * ((T + S) * (T + S))) * Qpoly T S) := by
  constructor
  · exact poly_eq_elliptic_beq T S u v p q F hu hv hp hq hF eOrthImL (.const 0) rfl
  · exact poly_eq_elliptic_beq T S u v p q F hu hv hp hq hF eOrthReL eOrthReR rfl

private def eN0 : PolyExpr := .add (sq eH0r) (sq eH0i)
private def eN1 : PolyExpr := .add (sq eH1r) (sq eH1i)
private def eN2 : PolyExpr := .add (sq eH2r) (sq eH2i)
private def eN0R : PolyExpr := .mul (.mul (.const 4) (sq eS)) (sq (.add eT eS))
private def eN12SumR : PolyExpr :=
  .mul (.mul (.mul (.const 4) (.add eT eS)) (.sub (.add (.add eT (.const 1)) eS) (sq eS))) eQpoly
private def eN12ProdR : PolyExpr :=
  sq (.mul (.mul (.mul (.const 2) eS) (sq (.add eT eS))) eQpoly)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
theorem elliptic_norm_identities
    (T S u v p q F : Int)
    (hu : u * u = T + 1) (hv : v * v = T - 1)
    (hp : p * p = 1 + S) (hq : q * q = 1 - S)
    (hF : F * F = T + 2 * S + 1) :
    let h0r := 2 * S * (S * T + 1)
    let h0i := 2 * S * p * q * u * v
    let h1r := (-(S * S * T) + S * S + 2 * S * T + T * T + T) + T * F * p * q * u
    let h1i := -(S * (T + 1) * F * v) - S * p * q * u * v
    let h2r := (-(S * S * T) + S * S + 2 * S * T + T * T + T) - T * F * p * q * u
    let h2i := S * (T + 1) * F * v - S * p * q * u * v
    let n0 := h0r * h0r + h0i * h0i
    let n1 := h1r * h1r + h1i * h1i
    let n2 := h2r * h2r + h2i * h2i
    (n0 = 4 * (S * S) * ((T + S) * (T + S))) ∧
    (n1 + n2 = 4 * (T + S) * (T + 1 + S - S * S) * Qpoly T S) ∧
    (n1 * n2 = (2 * S * ((T + S) * (T + S)) * Qpoly T S) * (2 * S * ((T + S) * (T + S)) * Qpoly T S)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq_elliptic_beq T S u v p q F hu hv hp hq hF eN0 eN0R rfl
  · exact poly_eq_elliptic_beq T S u v p q F hu hv hp hq hF (.add eN1 eN2) eN12SumR rfl
  · exact poly_eq_elliptic_beq T S u v p q F hu hv hp hq hF (.mul eN1 eN2) eN12ProdR rfl

private def eWCS1L : PolyExpr :=
  .add (.mul (.mul (.mul (.const 4) (.add eT eS)) (.sub (.add (.add eT (.const 1)) eS) (sq eS))) eQpoly)
       (.mul (.mul (.mul (.const 4) eS) (sq (.add eT eS))) eQpoly)
private def eWCS1R : PolyExpr :=
  .mul (.mul (.mul (.mul (.const 4) (.add eT eS)) (.add eT (.const 1))) (.add (.const 1) eS)) eQpoly
private def eWCS2L : PolyExpr := .add eQpoly (.mul (.const 2) eS)
private def eWCS2R : PolyExpr := .mul (.add eT (.const 1)) (.add eT eS)
private def eWCS3L : PolyExpr := .mul eWCS1R eWCS2L
private def eWCS3R : PolyExpr :=
  .mul (.mul (.mul (.mul (.const 4) (sq (.add eT eS))) (sq (.add eT (.const 1)))) (.add (.const 1) eS)) eQpoly

theorem elliptic_weighted_cs_cancellation (T S : Int) :
    (4 * (T + S) * (T + 1 + S - S * S) * Qpoly T S + 4 * S * ((T + S) * (T + S)) * Qpoly T S
      = 4 * (T + S) * (T + 1) * (1 + S) * Qpoly T S) ∧
    (Qpoly T S + 2 * S = (T + 1) * (T + S)) ∧
    (4 * (T + S) * (T + 1) * (1 + S) * Qpoly T S * (Qpoly T S + 2 * S)
      = 4 * ((T + S) * (T + S)) * ((T + 1) * (T + 1)) * (1 + S) * Qpoly T S) := by
  let env : Nat → Int | 0 => T | 1 => S | _ => 0
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq_of_beq env eWCS1L eWCS1R rfl
  · exact poly_eq_of_beq env eWCS2L eWCS2R rfl
  · exact poly_eq_of_beq env eWCS3L eWCS3R rfl

private def eMtL : PolyExpr :=
  .add (.add (.const 4) (sq (.add eT (.const 1)))) (.mul (.sub eT (.const 1)) (.add eT (.const 3)))
private def eMtR : PolyExpr := .mul (.const 2) (sq (.add eT (.const 1)))

theorem unitary_Mt_row_norm_identity (t : Int) :
    4 + (t + 1) * (t + 1) + (t - 1) * (t + 3) = 2 * ((t + 1) * (t + 1)) := by
  let env : Nat → Int | 0 => t | _ => 0
  exact poly_eq_of_beq env eMtL eMtR rfl

/-! ## Section 2: Theorem 2(a) Strict Non-Attainment on Omega_{pi/4} -/

private def eQt1L : PolyExpr :=
  .sub (.mul eT (.add (sq eT) (.const 2))) (.add (.mul (.const 2) (cube eT)) (.mul (.const 3) eT))
private def eQt1R : PolyExpr := .neg (.mul eT (.add (sq eT) (.const 1)))
private def eQt2L : PolyExpr := .add (.const 1) (.mul (sq eT) (.add (sq eT) (.const 2)))
private def eQt2R : PolyExpr := sq (.add (sq eT) (.const 1))

theorem Qt_trace_im_identities (b beta : Int) (hb : beta * beta = b * b + 2) :
    let ar := (1 : Int)
    let ai := -(b * beta)
    let Br := -beta
    let Bi := 2 * (b * (b * b)) + 3 * b
    ((-Br) * (-ai) + (-Bi) * ar = -(b * (b * b + 1))) ∧
    (ar * ar + ai * ai = (b * b + 1) * (b * b + 1)) := by
  dsimp only
  have h1 : - -beta * - -(b * beta) + -(2 * (b * (b * b)) + 3 * b) * 1
      = b * (beta * beta) - (2 * (b * (b * b)) + 3 * b) := by
    let env : Nat → Int | 0 => b | 1 => beta | _ => 0
    have heq : ((- -beta) * (- -(b * beta)) + -(2 * (b * (b * b)) + 3 * b) * 1)
        = (b * (beta * beta) - (2 * (b * (b * b)) + 3 * b)) := by
      have : ∀ x y : Int, (- -x) * (- -(y * x)) + -(2 * (y * (y * y)) + 3 * y) * 1
          = y * (x * x) - (2 * (y * (y * y)) + 3 * y) := by
        intro x y
        let e : Nat → Int | 0 => x | 1 => y | _ => 0
        exact poly_eq_of_beq e
          (.add (.mul (.neg (.neg (.var 0))) (.neg (.neg (.mul (.var 1) (.var 0)))))
                (.mul (.neg (.add (.mul (.const 2) (cube (.var 1))) (.mul (.const 3) (.var 1)))) (.const 1)))
          (.sub (.mul (.var 1) (sq (.var 0)))
                (.add (.mul (.const 2) (cube (.var 1))) (.mul (.const 3) (.var 1))))
          rfl
      exact this beta b
    exact heq
  have h2 : (1 : Int) * 1 + -(b * beta) * -(b * beta) = 1 + (b * b) * (beta * beta) := by
    let e : Nat → Int | 0 => b | 1 => beta | _ => 0
    exact poly_eq_of_beq e
      (.add (.mul (.const 1) (.const 1)) (.mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1)))))
      (.add (.const 1) (.mul (sq (.var 0)) (sq (.var 1))))
      rfl
  rw [h1, h2, hb]
  let env : Nat → Int | 0 => b | _ => 0
  constructor
  · exact poly_eq_of_beq env eQt1L eQt1R rfl
  · exact poly_eq_of_beq env eQt2L eQt2R rfl

theorem Qt_trace_im_strictly_pos (b : Int) (hb : 0 < b) :
    0 < b * (b * b + 1) := by
  have h1 : 0 ≤ b * b := Int.mul_nonneg (Int.le_of_lt hb) (Int.le_of_lt hb)
  have h2 : 0 < b * b + 1 := by omega
  exact Int.mul_pos hb h2

/-! ## Section 3: Theorem 1(b) Quarter-Plane S_{pi/4} Algebraic Identities -/

private def ezr : PolyExpr := .var 0
private def ezi : PolyExpr := .var 1
private def es  : PolyExpr := .var 2
private def epr : PolyExpr := .sub (.mul (.sub ezr es) ezr) (.mul ezi (.sub ezi es))
private def epi : PolyExpr := .add (.mul (.sub ezr es) (.sub ezi es)) (.mul ezi ezr)
private def emr : PolyExpr := .sub (.mul (.sub ezr es) ezr) (.mul ezi (.add ezi es))
private def emi : PolyExpr := .add (.mul (.sub ezr es) (.add ezi es)) (.mul ezi ezr)

theorem quarter_plane_contraction_decomp (zr zi s : Int) :
    let lhs_r := 2 * (zr * zr - zi * zi - s * s)
    let lhs_i := 2 * (2 * zr * zi)
    let p_r := (zr - s) * zr - zi * (zi - s)
    let p_i := (zr - s) * (zi - s) + zi * zr
    let m_r := (zr - s) * zr - zi * (zi + s)
    let m_i := (zr - s) * (zi + s) + zi * zr
    let rhs_r := (p_r - p_i) + (m_r + m_i)
    let rhs_i := (p_r + p_i) + (m_i - m_r)
    let sq_r := 2 * ((zr - s) * (zr - s) - zi * zi)
    let sq_i := 2 * (2 * (zr - s) * zi)
    let pr_r := (p_r + p_i) + (m_r - m_i)
    let pr_i := (p_i - p_r) + (m_r + m_i)
    (lhs_r = rhs_r ∧ lhs_i = rhs_i) ∧ (sq_r = pr_r ∧ sq_i = pr_i) := by
  let env : Nat → Int | 0 => zr | 1 => zi | 2 => s | _ => 0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact poly_eq_of_beq env
      (.mul (.const 2) (.sub (.sub (sq ezr) (sq ezi)) (sq es)))
      (.add (.sub epr epi) (.add emr emi)) rfl
  · exact poly_eq_of_beq env
      (.mul (.const 2) (.mul (.mul (.const 2) ezr) ezi))
      (.add (.add epr epi) (.sub emi emr)) rfl
  · exact poly_eq_of_beq env
      (.mul (.const 2) (.sub (sq (.sub ezr es)) (sq ezi)))
      (.add (.add epr epi) (.sub emr emi)) rfl
  · exact poly_eq_of_beq env
      (.mul (.const 2) (.mul (.mul (.const 2) (.sub ezr es)) ezi))
      (.add (.sub epi epr) (.add emr emi)) rfl

private def ear : PolyExpr := .add (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))
private def eai : PolyExpr := .add (.add (.var 0) (.var 1)) (.sub (.var 3) (.var 2))
private def ebr : PolyExpr := .sub (.sub (.var 0) (.var 1)) (.add (.var 2) (.var 3))
private def ebi : PolyExpr := .sub (.add (.var 0) (.var 1)) (.sub (.var 3) (.var 2))
private def eParL : PolyExpr := .add (.add (sq ear) (sq eai)) (.add (sq ebr) (sq ebi))
private def eParR : PolyExpr := .mul (.const 4) (.add (.add (sq (.var 0)) (sq (.var 1))) (.add (sq (.var 2)) (sq (.var 3))))

theorem quarter_plane_parallelogram_identity (ur ui vr vi : Int) :
    let a_r := (ur - ui) + (vr + vi)
    let a_i := (ur + ui) + (vi - vr)
    let b_r := (ur - ui) - (vr + vi)
    let b_i := (ur + ui) - (vi - vr)
    (a_r * a_r + a_i * a_i) + (b_r * b_r + b_i * b_i) = 4 * ((ur * ur + ui * ui) + (vr * vr + vi * vi)) := by
  let env : Nat → Int | 0 => ur | 1 => ui | 2 => vr | 3 => vi | _ => 0
  exact poly_eq_of_beq env eParL eParR rfl

private def eQuadL : PolyExpr :=
  .sub (.mul (.const 2) (.add (.add (.var 0) (.mul (.mul (.const 2) (.var 2)) (.var 1))) (sq (.var 2))))
       (.add (.sub (.var 0) (.mul (.mul (.const 2) (.var 2)) (.var 1))) (sq (.var 2)))
private def eQuadR : PolyExpr :=
  .add (.add (.var 0) (.mul (.mul (.const 6) (.var 2)) (.var 1))) (sq (.var 2))

theorem quadratic_positivity_algebraic_equiv (n2 r w : Int) :
    2 * (n2 + 2 * w * r + w * w) - (n2 - 2 * w * r + w * w) = n2 + 6 * w * r + w * w := by
  let env : Nat → Int | 0 => n2 | 1 => r | 2 => w | _ => 0
  exact poly_eq_of_beq env eQuadL eQuadR rfl

/-! ## Section 4: Theorem 3 & 4 Critical Radius Identity and Exact Z[sqrt(3), i] 4x4 Witness -/

private def eCritL : PolyExpr := .sub (.mul (sq eT) (.add (.const 1) eS)) (.sub (.const 1) eS)
private def eCritR : PolyExpr := .add (.sub (sq eT) (.const 1)) (.mul (.add (sq eT) (.const 1)) eS)

theorem c_crit_cancellation_identity (K s : Int) :
    (K * K) * (1 + s) - (1 - s) = (K * K - 1) + (K * K + 1) * s := by
  let env : Nat → Int | 0 => K | 1 => s | _ => 0
  exact poly_eq_of_beq env eCritL eCritR rfl

structure ZSqrt3I where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

namespace ZSqrt3I

def zero : ZSqrt3I := ⟨0, 0, 0, 0⟩
def ofInt (n : Int) : ZSqrt3I := ⟨n, 0, 0, 0⟩

def add (x y : ZSqrt3I) : ZSqrt3I :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def mul (x y : ZSqrt3I) : ZSqrt3I :=
  ⟨x.a * y.a + 3 * x.b * y.b - x.c * y.c - 3 * x.d * y.d,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + 3 * x.b * y.d + x.c * y.a + 3 * x.d * y.b,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩

def abs2 (x : ZSqrt3I) : Int × Int :=
  (x.a * x.a + 3 * x.b * x.b + x.c * x.c + 3 * x.d * x.d,
   2 * (x.a * x.b + x.c * x.d))

end ZSqrt3I

def intLtBool : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .negSucc a, .negSucc b => Nat.blt b a

def intLeBool (a b : Int) : Bool := !intLtBool b a

def zsqrt3GtZero (u v : Int) : Bool :=
  if intIsZero u && intIsZero v then false
  else if intLeBool 0 u && intLeBool 0 v then true
  else if intLeBool u 0 && intLeBool v 0 then false
  else if intLtBool 0 u && intLtBool v 0 then intLtBool (3 * v * v) (u * u)
  else intLtBool (u * u) (3 * v * v)

abbrev Vec4 := Fin 4 → ZSqrt3I
abbrev Mat4 := Fin 4 → Fin 4 → ZSqrt3I

def matMul4 (M N : Mat4) : Mat4 := fun i j =>
  ZSqrt3I.add
    (ZSqrt3I.add (ZSqrt3I.mul (M i 0) (N 0 j)) (ZSqrt3I.mul (M i 1) (N 1 j)))
    (ZSqrt3I.add (ZSqrt3I.mul (M i 2) (N 2 j)) (ZSqrt3I.mul (M i 3) (N 3 j)))

def matVec4 (M : Mat4) (v : Vec4) : Vec4 := fun i =>
  ZSqrt3I.add
    (ZSqrt3I.add (ZSqrt3I.mul (M i 0) (v 0)) (ZSqrt3I.mul (M i 1) (v 1)))
    (ZSqrt3I.add (ZSqrt3I.mul (M i 2) (v 2)) (ZSqrt3I.mul (M i 3) (v 3)))

def matAddDiag (M : Mat4) (g : Int) : Mat4 := fun i j =>
  if i.val == j.val then ZSqrt3I.add (M i j) (ZSqrt3I.ofInt g) else M i j

def vecNormSq (v : Vec4) : Int × Int :=
  let (u0, v0) := (v 0).abs2
  let (u1, v1) := (v 1).abs2
  let (u2, v2) := (v 2).abs2
  let (u3, v3) := (v 3).abs2
  (u0 + u1 + u2 + u3, v0 + v1 + v2 + v3)

def witnessB_pi6 : Mat4
  | 0, 0 => ZSqrt3I.ofInt 3   | 0, 1 => ZSqrt3I.ofInt 0   | 0, 2 => ZSqrt3I.ofInt (-7) | 0, 3 => ZSqrt3I.ofInt (-2)
  | 1, 0 => ZSqrt3I.ofInt 0   | 1, 1 => ZSqrt3I.ofInt 0   | 1, 2 => ZSqrt3I.ofInt (-2) | 1, 3 => ZSqrt3I.ofInt (-4)
  | 2, 0 => ZSqrt3I.ofInt (-7)| 2, 1 => ZSqrt3I.ofInt (-2)| 2, 2 => ZSqrt3I.ofInt 3    | 2, 3 => ZSqrt3I.ofInt 0
  | 3, 0 => ZSqrt3I.ofInt (-2)| 3, 1 => ZSqrt3I.ofInt (-4)| 3, 2 => ZSqrt3I.ofInt 0    | 3, 3 => ZSqrt3I.ofInt 0

def witness2J_pi6 : Mat4
  | 0, 0 => ⟨0, 1, 1, 0⟩
  | 1, 1 => ⟨0, 1, 1, 0⟩
  | 2, 2 => ⟨0, 1, -1, 0⟩
  | 3, 3 => ⟨0, 1, -1, 0⟩
  | _, _ => ZSqrt3I.zero

theorem witnessB_pi6_symm : ∀ i j : Fin 4, witnessB_pi6 i j = witnessB_pi6 j i := by
  decide

def witness2A_pi6 : Mat4 := matMul4 (matMul4 witnessB_pi6 witness2J_pi6) witnessB_pi6
def witness8A3_pi6 : Mat4 := matMul4 (matMul4 witness2A_pi6 witness2A_pi6) witness2A_pi6

def witnessU_pi6 : Vec4
  | 0 => ⟨6094523, 0, 7082528, 0⟩
  | 1 => ⟨-6013040, 0, -7990203, 0⟩
  | 2 => ⟨7704138, 0, 5286934, 0⟩
  | 3 => ⟨-8597540, 0, -5107084, 0⟩

def witnessVin_pi6 : Vec4 :=
  matVec4 (matAddDiag witness8A3_pi6 1800000)
    (matVec4 (matAddDiag witness8A3_pi6 64000)
      (matVec4 (matAddDiag witness8A3_pi6 2880) witnessU_pi6))

def witnessWout_pi6 : Vec4 :=
  matVec4 (matAddDiag witness8A3_pi6 (-1800000))
    (matVec4 (matAddDiag witness8A3_pi6 (-64000))
      (matVec4 (matAddDiag witness8A3_pi6 (-2880)) witnessU_pi6))

theorem sector_pi6_witness_4x4_rayleigh :
    let (vu, vv) := vecNormSq witnessVin_pi6
    let (wu, wv) := vecNormSq witnessWout_pi6
    zsqrt3GtZero vu vv = true ∧
    zsqrt3GtZero (1000000 * wu - 2337841 * vu) (1000000 * wv - 2337841 * vv) = true := by
  decide

end CrouzeixHyperbola
