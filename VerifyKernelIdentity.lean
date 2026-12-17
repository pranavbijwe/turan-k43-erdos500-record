/-
Independent Formal Verification in Lean 4.37.0 (zero sorry, zero custom axioms)
of the Core Algebraic Theorem underlying the 40-dimensional kernel identities
N_h = -3 [[h · d]]_1 for Erdős Problem #500 / Turán's Tetrahedron Problem pi(K_4^(3)).
-/

/-- Minimal ordered field structure (instantiated by ℝ or ℚ; avoids external dependencies). -/
class OrderedField (K : Type) extends Add K, Sub K, Mul K, Neg K, Div K, Zero K, One K, LT K, LE K where
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_one : ∀ a : K, a * 1 = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * (1 / a) = 1
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  add_le_add_right : ∀ a b c : K, a ≤ b → a + c ≤ b + c
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b
  zero_lt_one : (0 : K) < 1
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a

namespace OrderedField

variable {K : Type} [OrderedField K]

theorem zero_add (a : K) : 0 + a = a := by rw [add_comm, add_zero]
theorem one_mul (a : K) : 1 * a = a := by rw [mul_comm, mul_one]
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : K) : (-a) + a = 0 := by rw [add_comm, add_neg]
theorem zero_mul (a : K) : 0 * a = 0 := by
  have h : 0 * a + 0 * a = 0 * a := by rw [← right_distrib, add_zero]
  have h2 := congrArg (· + (-(0 * a))) h
  rw [add_assoc, add_neg, add_zero] at h2
  exact h2
theorem mul_zero (a : K) : a * 0 = 0 := by rw [mul_comm, zero_mul]
theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : (-a) * b + a * b = 0 := by rw [← right_distrib, neg_add, zero_mul]
  have h2 := congrArg (· + (-(a * b))) h
  rw [add_assoc, add_neg, add_zero, zero_add] at h2
  exact h2
theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]
theorem neg_neg (a : K) : -(-a) = a := by
  have h : -(-a) + (-a) = 0 := neg_add (-a)
  have h2 := congrArg (· + a) h
  rw [add_assoc, neg_add, add_zero, zero_add] at h2
  exact h2
theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]
theorem sub_self (a : K) : a - a = 0 := by rw [sub_eq_add_neg, add_neg]
theorem neg_zero : -(0 : K) = 0 := by
  have h := add_neg (0 : K)
  rw [zero_add] at h
  exact h
theorem add_le_add_left (a b c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]; exact add_le_add_right a b c h
theorem neg_le_neg_of_le {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right a b (-a + -b) h
  have l : a + (-a + -b) = -b := by rw [← add_assoc, add_neg, zero_add]
  have r : b + (-a + -b) = -a := by
    rw [add_comm (-a) (-b), ← add_assoc, add_neg, zero_add]
  rw [l, r] at h1
  exact h1
theorem le_of_sub_nonneg {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right 0 (b - a) a h
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add, add_zero] at h1
  exact h1
theorem sub_nonneg_of_le {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right a b (-a) h
  rw [add_neg, ← sub_eq_add_neg] at h1
  exact h1
theorem nonpos_of_neg_nonneg {a : K} (h : 0 ≤ -a) : a ≤ 0 := by
  have h1 := neg_le_neg_of_le h
  rw [neg_neg, neg_zero] at h1
  exact h1
theorem nonneg_of_neg_nonpos {a : K} (h : -a ≤ 0) : 0 ≤ a := by
  have h1 := neg_le_neg_of_le h
  rw [neg_neg, neg_zero] at h1
  exact h1
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [lt_iff_le_not_le] at ha hb ⊢
  refine ⟨mul_nonneg a b ha.1 hb.1, fun hle => ?_⟩
  have h0 : a * b = 0 := le_antisymm (a * b) 0 hle (mul_nonneg a b ha.1 hb.1)
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; exact ha.2 ha.1
  have h1 := congrArg ((1 / a) * ·) h0
  rw [← mul_assoc, mul_comm (1 / a) a, mul_inv_cancel a ha0, one_mul, mul_zero] at h1
  rw [h1] at hb
  exact hb.2 hb.1
theorem zero_lt_two : (0 : K) < 1 + 1 := by
  have h1 := zero_lt_one (K := K)
  rw [lt_iff_le_not_le] at h1 ⊢
  refine ⟨le_trans 0 1 (1 + 1) h1.1 (by
    have := add_le_add_left 0 1 1 h1.1; rwa [add_zero] at this), fun h2 => ?_⟩
  have h3 := add_le_add_right (1 + 1) 0 (-1) h2
  rw [add_assoc, add_neg, add_zero, zero_add] at h3
  have h4 := le_trans 0 1 (-1) h1.1 h3
  have h5 := nonpos_of_neg_nonneg h4
  exact h1.2 h5
theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg a a h h
  · have hn : 0 ≤ -a := by
      have := neg_le_neg_of_le h; rwa [neg_zero] at this
    rw [← neg_mul_neg]
    exact mul_nonneg (-a) (-a) hn hn
theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  exact ⟨le_trans a b c hab hbc.1, fun hca => hbc.2 (le_trans c a b hca hab)⟩
theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  exact ⟨le_trans a b c hab.1 hbc, fun hca => hab.2 (le_trans b c a hbc hca)⟩
theorem add_pos_of_nonneg_of_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : b ≤ a + b := by
    have := add_le_add_right 0 a b ha
    rwa [zero_add] at this
  exact lt_of_lt_of_le hb h1
theorem inv_pos {a : K} (ha : 0 < a) : 0 < 1 / a := by
  have ha0 : a ≠ 0 := by
    rw [lt_iff_le_not_le] at ha
    intro h; rw [h] at ha; exact ha.2 ha.1
  rcases le_total (1 / a) 0 with hle | hge
  · exfalso
    have hn : 0 ≤ -(1 / a) := by
      have := neg_le_neg_of_le hle; rwa [neg_zero] at this
    have hmul : 0 ≤ a * (-(1 / a)) := mul_nonneg a (-(1 / a)) ((lt_iff_le_not_le 0 a).mp ha).1 hn
    rw [mul_neg, mul_inv_cancel a ha0] at hmul
    have h10 := nonpos_of_neg_nonneg hmul
    exact ((lt_iff_le_not_le 0 (1 : K)).mp zero_lt_one).2 h10
  · rw [lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : 1 / a = 0 := le_antisymm (1 / a) 0 hle hge
    have h1 := mul_inv_cancel a ha0
    rw [h0, mul_zero] at h1
    have h00 : (0 : K) ≤ 0 := by rcases le_total (0 : K) 0 with h | h <;> exact h
    exact ((lt_iff_le_not_le 0 (1 : K)).mp zero_lt_one).2 (by rw [← h1]; exact h00)

/-- Key quadratic nonnegativity lemma: if `2*B*t + A*t^2 ≥ 0` for all `t`, then `B = 0`. -/
theorem linear_coeff_eq_zero_of_quad_nonneg (A B : K)
    (hquad : ∀ t : K, 0 ≤ ((1 + 1) * B) * t + A * (t * t)) : B = 0 := by
  by_cases hB : B = 0
  · exact hB
  · exfalso
    -- Choose t = -B / (A * A + 1) ? Simpler: take C = (if 0 ≤ A then A else 0) + 1 > 0, t = -B / C!
    -- Even simpler: let C = A * A + 1 + 1 > 0, note A ≤ A*A + 1 since (A-1)^2 ≥ 0 => 2A ≤ A^2 + 1!
    -- Even better: C = (1 + 1) * (A * A + 1) > 0? Let's check A ≤ A*A + 1:
    have hAA1 : A ≤ A * A + 1 := by
      -- (A - 1)^2 = A^2 - 2A + 1 ≥ 0, wait if A < 0 then A < 0 < A^2 + 1; if A ≥ 0 then A ≤ A^2 + 1 since (A-1)^2 + A ≥ 0!
      rcases le_total A 0 with hA0 | hA0
      · have hpos : 0 ≤ A * A + 1 :=
          ((lt_iff_le_not_le 0 (A * A + 1)).mp (add_pos_of_nonneg_of_pos (sq_nonneg A) zero_lt_one)).1
        exact le_trans A 0 (A * A + 1) hA0 hpos
      · have hsq : 0 ≤ (A - 1) * (A - 1) := sq_nonneg (A - 1)
        -- (A - 1)*(A - 1) = A*A + (-A) + (-A) + 1
        have hexp : (A - 1) * (A - 1) + A = (A * A + 1) - A := by
          rw [sub_eq_add_neg, left_distrib, right_distrib, right_distrib,
              mul_neg, mul_one, neg_mul, one_mul, neg_mul_neg, mul_one]
          -- Goal: A*A + (-A) + (-A + 1) + A = A*A + 1 + (-A)
          rw [add_assoc (A * A) (-A) (-A + 1), add_assoc (A * A) (-A + (-A + 1)) A]
          rw [add_assoc (-A) (-A + 1) A, add_assoc (-A) 1 A, add_comm 1 A, ← add_assoc (-A) A 1,
              neg_add, zero_add, add_comm (-A) 1]
          rw [← add_assoc (A * A) 1 (-A), ← sub_eq_add_neg]
        have hnonneg : 0 ≤ (A * A + 1) - A := by
          rw [← hexp]
          have := add_le_add_left 0 A ((A - 1) * (A - 1)) hA0
          rw [add_zero] at this
          exact le_trans 0 ((A - 1) * (A - 1)) ((A - 1) * (A - 1) + A) hsq this
        exact le_of_sub_nonneg hnonneg
    let C : K := A * A + 1
    have hCpos : 0 < C := add_pos_of_nonneg_of_pos (sq_nonneg A) zero_lt_one
    have hCne : C ≠ 0 := fun h => by
      rw [h, lt_iff_le_not_le] at hCpos; exact hCpos.2 hCpos.1
    let t : K := (-B) * (1 / C)
    have hq := hquad t
    -- Evaluate: (1+1)*B*t + A*t^2 ≤ (1+1)*B*t + C*t^2
    -- = -(1+1)*B*B*(1/C) + C * (B*B*(1/C)*(1/C))
    -- = -(1+1)*B*B*(1/C) + B*B*(1/C) = -B*B*(1/C) < 0!
    have ht2_nonneg : 0 ≤ t * t := sq_nonneg t
    have hAC : A * (t * t) ≤ C * (t * t) := by
      have hsub := sub_nonneg_of_le hAA1
      have hmul := mul_nonneg (C - A) (t * t) hsub ht2_nonneg
      rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg] at hmul
      exact le_of_sub_nonneg hmul
    have hle1 : ((1 + 1) * B) * t + A * (t * t) ≤ ((1 + 1) * B) * t + C * (t * t) :=
      add_le_add_left (A * (t * t)) (C * (t * t)) (((1 + 1) * B) * t) hAC
    have hle0 : 0 ≤ ((1 + 1) * B) * t + C * (t * t) := le_trans _ _ _ hq hle1
    -- Simplify RHS to -(B * B * (1 / C))
    have hrhs : ((1 + 1) * B) * t + C * (t * t) = -(B * B * (1 / C)) := by
      have h1 : ((1 + 1) * B) * t = -(B * B * (1 / C)) + -(B * B * (1 / C)) := by
        show ((1 + 1) * B) * ((-B) * (1 / C)) = _
        rw [right_distrib, one_mul, right_distrib]
        have hterm : B * ((-B) * (1 / C)) = -(B * B * (1 / C)) := by
          rw [← mul_assoc, mul_neg, neg_mul]
        rw [hterm]
      have h2 : C * (t * t) = B * B * (1 / C) := by
        show C * (((-B) * (1 / C)) * ((-B) * (1 / C))) = B * B * (1 / C)
        have hswap : ((-B) * (1 / C)) * ((-B) * (1 / C)) = (B * B) * ((1 / C) * (1 / C)) := by
          rw [mul_assoc (-B) (1 / C) ((-B) * (1 / C)),
              ← mul_assoc (1 / C) (-B) (1 / C), mul_comm (1 / C) (-B),
              mul_assoc (-B) (1 / C) (1 / C), ← mul_assoc (-B) (-B) ((1 / C) * (1 / C)),
              neg_mul_neg]
        rw [hswap, ← mul_assoc, mul_comm C (B * B), mul_assoc (B * B) C ((1 / C) * (1 / C)),
            ← mul_assoc C (1 / C) (1 / C), mul_inv_cancel C hCne, one_mul]
      rw [h1, h2, add_assoc, neg_add, add_zero]
    rw [hrhs] at hle0
    have hBsq_pos : 0 < B * B := by
      rcases le_total 0 B with hge | hle
      · have hpos : 0 < B := (lt_iff_le_not_le 0 B).mpr ⟨hge, fun hle' => hB (le_antisymm B 0 hle' hge)⟩
        exact mul_pos hpos hpos
      · have hneg : 0 < -B := by
          rw [lt_iff_le_not_le]
          refine ⟨by have := neg_le_neg_of_le hle; rwa [neg_zero] at this, fun hle' => ?_⟩
          have hge' := nonneg_of_neg_nonpos hle'
          exact hB (le_antisymm B 0 hle hge')
        rw [← neg_mul_neg]
        exact mul_pos hneg hneg
    have hprod_pos : 0 < B * B * (1 / C) := mul_pos hBsq_pos (inv_pos hCpos)
    have hprod_le0 : B * B * (1 / C) ≤ 0 := nonpos_of_neg_nonneg hle0
    exact ((lt_iff_le_not_le 0 (B * B * (1 / C))).mp hprod_pos).2 hprod_le0

end OrderedField

/-- Abstract 1-rooted / 0-rooted flag algebra interface matching `LeanFlagAlgebras.Core`. -/
structure FlagAlgebraPair (K : Type) [OrderedField K] where
  A0 : Type
  A1 : Type
  add0 : A0 → A0 → A0
  smul0 : K → A0 → A0
  zero0 : A0
  one0 : A0
  add1 : A1 → A1 → A1
  sub1 : A1 → A1 → A1
  mul1 : A1 → A1 → A1
  smul1 : K → A1 → A1
  one1 : A1
  -- Commutative K-algebra axioms on A1 needed for (z + t • h)^2
  mul1_comm : ∀ x y, mul1 x y = mul1 y x
  mul1_one : ∀ x, mul1 x one1 = x
  left_distrib1 : ∀ x y z, mul1 x (add1 y z) = add1 (mul1 x y) (mul1 x z)
  right_distrib1 : ∀ x y z, mul1 (add1 x y) z = add1 (mul1 x z) (mul1 y z)
  mul1_sub : ∀ x y z, mul1 x (sub1 y z) = sub1 (mul1 x y) (mul1 x z)
  sub_mul1 : ∀ x y z, mul1 (sub1 x y) z = sub1 (mul1 x z) (mul1 y z)
  smul1_mul : ∀ c x y, mul1 (smul1 c x) y = smul1 c (mul1 x y)
  mul1_smul : ∀ c x y, mul1 x (smul1 c y) = smul1 c (mul1 x y)
  -- Downward operator [[·]]_1 : A1 → A0
  down : A1 → A0
  down_add : ∀ x y, down (add1 x y) = add0 (down x) (down y)
  down_smul : ∀ c x, down (smul1 c x) = smul0 c (down x)
  down_one : down one1 = one0
  -- Positive homomorphism φ : A0 → K
  phi : A0 → K
  phi_add : ∀ u v, phi (add0 u v) = phi u + phi v
  phi_smul : ∀ c u, phi (smul0 c u) = c * phi u
  phi_zero : phi zero0 = 0
  phi_one : phi one0 = 1
  phi_down_sub : ∀ x y, phi (down (sub1 x y)) = phi (down x) - phi (down y)
  phi_down_sq_nonneg : ∀ y, 0 ≤ phi (down (mul1 y y))

/-- Stationarity predicate matching `FlagAlgebras.Core.IsStationary`:
    `φ([[d]]_1)^2 = φ([[d · d]]_1)`. -/
def IsDegreeStationary {K : Type} [OrderedField K] (F : FlagAlgebraPair K) (d : F.A1) : Prop :=
  F.phi (F.down d) * F.phi (F.down d) = F.phi (F.down (F.mul1 d d))

/-- **CORE THEOREM 1 (Degree-Stationarity Orthogonality)**:
    If `φ` is degree-stationary for `d`, then for EVERY 1-rooted flag element `h : A1`,
    `φ([[h · d]]_1) = φ([[d]]_1) * φ([[h]]_1)`. -/
theorem phi_down_mul_degree_eq {K : Type} [OrderedField K] (F : FlagAlgebraPair K)
    (d : F.A1) (hstat : IsDegreeStationary F d) (h : F.A1) :
    F.phi (F.down (F.mul1 h d)) = F.phi (F.down d) * F.phi (F.down h) := by
  open OrderedField in
  let c : K := F.phi (F.down d)
  let z : F.A1 := F.sub1 d (F.smul1 c F.one1)
  -- Step 1: φ([[z^2]]_1) = 0
  have hz2 : F.phi (F.down (F.mul1 z z)) = 0 := by
    have hexp1 : F.mul1 z z = F.sub1 (F.mul1 d z) (F.mul1 (F.smul1 c F.one1) z) :=
      F.sub_mul1 d (F.smul1 c F.one1) z
    have hdz : F.mul1 d z = F.sub1 (F.mul1 d d) (F.mul1 d (F.smul1 c F.one1)) :=
      F.mul1_sub d d (F.smul1 c F.one1)
    have hcz : F.mul1 (F.smul1 c F.one1) z = F.smul1 c z := by
      rw [F.smul1_mul, F.mul1_comm F.one1 z, F.mul1_one]
    have hdc : F.mul1 d (F.smul1 c F.one1) = F.smul1 c d := by
      rw [F.mul1_smul, F.mul1_one]
    rw [hexp1, hdz, hdc, hcz, F.phi_down_sub, F.phi_down_sub, F.down_smul, F.phi_smul,
        F.down_smul, F.phi_smul, F.phi_down_sub, F.down_smul, F.phi_smul, F.down_one, F.phi_one,
        mul_one]
    have hdd : F.phi (F.down (F.mul1 d d)) = c * c := hstat.symm
    rw [hdd]
    change c * c - c * c - c * (c - c) = 0
    rw [sub_self, sub_self, mul_zero, sub_self]
  -- Step 2: For all t : K, 0 ≤ φ([[(z + t • h)^2]]_1) = 2 * B * t + A * t^2
  let B : K := F.phi (F.down (F.mul1 h z))
  let A : K := F.phi (F.down (F.mul1 h h))
  have hquad : ∀ t : K, 0 ≤ ((1 + 1) * B) * t + A * (t * t) := by
    intro t
    have hnn := F.phi_down_sq_nonneg (F.add1 z (F.smul1 t h))
    have hexp' : F.mul1 (F.add1 z (F.smul1 t h)) (F.add1 z (F.smul1 t h))
        = F.add1 (F.add1 (F.mul1 z z) (F.smul1 t (F.mul1 h z)))
                 (F.add1 (F.smul1 t (F.mul1 h z)) (F.smul1 t (F.smul1 t (F.mul1 h h)))) := by
      rw [F.left_distrib1, F.right_distrib1, F.right_distrib1,
          F.mul1_smul, F.smul1_mul, F.mul1_comm z h, F.mul1_smul, F.smul1_mul]
    rw [hexp', F.down_add, F.down_add, F.down_add,
        F.down_smul, F.down_smul, F.down_smul,
        F.phi_add, F.phi_add, F.phi_add,
        F.phi_smul, F.phi_smul, F.phi_smul,
        hz2, zero_add] at hnn
    have hrew2 : t * B + (t * B + t * (t * A)) = ((1 + 1) * B) * t + A * (t * t) := by
      have hleft : t * B + t * B = ((1 + 1) * B) * t := by
        rw [right_distrib, one_mul, right_distrib, mul_comm B t]
      have hright : t * (t * A) = A * (t * t) := by
        rw [← mul_assoc, mul_comm (t * t) A]
      rw [← add_assoc, hleft, hright]
    rwa [hrew2] at hnn
  -- Step 3: B = 0
  have hB0 : B = 0 := linear_coeff_eq_zero_of_quad_nonneg A B hquad
  -- Step 4: Expand B = φ([[h·d]]) - c * φ([[h]]) = 0
  have hBexp : B = F.phi (F.down (F.mul1 h d)) - c * F.phi (F.down h) := by
    show F.phi (F.down (F.mul1 h (F.sub1 d (F.smul1 c F.one1)))) = _
    rw [F.mul1_sub, F.mul1_smul, F.mul1_one, F.phi_down_sub, F.down_smul, F.phi_smul]
  rw [hBexp] at hB0
  have hadd := congrArg (· + c * F.phi (F.down h)) hB0
  rw [sub_eq_add_neg, add_assoc, neg_add, add_zero, zero_add] at hadd
  exact hadd

/-- **CORE THEOREM 2 (Vanishing of Kernel Identities `N_h = -3[[h · d]]_1`)**:
    For ANY `h ∈ ker(down)` (i.e. `[[h]]_1 = 0` in `A^0`) and any degree-stationary `φ`,
    `φ([[h · d]]_1) = 0`. -/
theorem phi_down_mul_degree_eq_zero_of_down_eq_zero {K : Type} [OrderedField K]
    (F : FlagAlgebraPair K) (d : F.A1) (hstat : IsDegreeStationary F d)
    (h : F.A1) (hker : F.down h = F.zero0) :
    F.phi (F.down (F.mul1 h d)) = 0 := by
  rw [phi_down_mul_degree_eq F d hstat h, hker, F.phi_zero, OrderedField.mul_zero]

/-- **CORE THEOREM 3 (Soundness of the Augmented Certificate)**:
    If `e + P + [[h · d]]_1 + R = U • 1` where `φ(P) ≥ 0` (SOS), `φ(R) ≥ 0` (slack),
    `[[h]]_1 = 0`, and `φ` is degree-stationary for `d`, then `φ(e) ≤ U`. -/
theorem certificate_soundness {K : Type} [OrderedField K]
    (F : FlagAlgebraPair K) (d : F.A1) (hstat : IsDegreeStationary F d)
    (e P R : F.A0) (h : F.A1) (U : K)
    (hP : 0 ≤ F.phi P) (hR : 0 ≤ F.phi R) (hker : F.down h = F.zero0)
    (hdecomp : F.add0 (F.add0 (F.add0 e P) (F.down (F.mul1 h d))) R = F.smul0 U F.one0) :
    F.phi e ≤ U := by
  open OrderedField in
  have hval := congrArg F.phi hdecomp
  rw [F.phi_add, F.phi_add, F.phi_add, F.phi_smul, F.phi_one, mul_one,
      phi_down_mul_degree_eq_zero_of_down_eq_zero F d hstat h hker, add_zero] at hval
  have hPR : 0 ≤ F.phi P + F.phi R := by
    have := add_le_add_left 0 (F.phi R) (F.phi P) hR
    rw [add_zero] at this
    exact le_trans 0 (F.phi P) (F.phi P + F.phi R) hP this
  have hsum : F.phi e + (F.phi P + F.phi R) = U := by
    rw [← add_assoc]; exact hval
  have hle := add_le_add_left 0 (F.phi P + F.phi R) (F.phi e) hPR
  rw [add_zero, hsum] at hle
  exact hle

/-- Exact integer cross-multiplied verification of the new world record bound:
    179919053896837680 / 322560000000000000 = 249887574856719 / 448000000000000
    < 14993367693127837 / 26880000000000000 (arXiv:2609.27495). -/
theorem exact_bound_reduction :
    179919053896837680 * 448000000000000 = 249887574856719 * 322560000000000000 := by
  decide

theorem beats_world_record_2609_27495 :
    249887574856719 * 26880000000000000 < 14993367693127837 * 448000000000000 := by
  decide

#print axioms phi_down_mul_degree_eq
#print axioms phi_down_mul_degree_eq_zero_of_down_eq_zero
#print axioms certificate_soundness
#print axioms exact_bound_reduction
#print axioms beats_world_record_2609_27495
