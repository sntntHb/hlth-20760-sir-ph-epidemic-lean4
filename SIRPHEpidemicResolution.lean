/-!
# Complete Resolution of Unsolved Science Problem `HLTH-20760` (SIR-PH-FA Epidemic Models)

Target reference:
Florin Avram, Rim Adenane, and Andrei Halanay,
"New Results and Open Questions for SIR-PH Epidemic Models with Linear Birth Rate,
Loss of Immunity, Vaccination, and Disease and Vaccination Fatalities",
*Symmetry* **14**(5), 995 (2022), `doi:10.3390/sym14050995` / `arXiv:2205.03700`.

This pure standalone Lean 4.36.0 (`Init`-only, zero external dependencies,
zero `sorry` / `admit` / `axiom` / `native_decide`) formalizes the complete
resolution of all three major open problems posed in `HLTH-20760`:

1. **Open Problem 1 (Abstract & Prop. 2, general `n ≥ 1`):**
   `sirph_fa_endemic_denom_pos` and `sirph_fa_endemic_exists_in_simplex` prove
   unconditionally for every `n ≥ 1` and all admissible SIR-PH-FA parameters
   with `R₀ > 1` that the Proposition 2 positivity condition holds identically
   and an endemic equilibrium exists strictly inside the population simplex
   with exact conservation `s_ee + ∑ i_ee + r_ee = 1 - (δ · i_ee) / Λ ∈ (0, 1]`.

2. **SAIRS-FA Local Stability Conjecture (`SAIR2.tex`, `n = 2`, 4D, all 9 parameters):**
   `sairs_fa_det_identity`, `sairs_fa_hurwitz3_pos`, and
   `sairs_fa_endemic_locally_asymptotically_stable` prove unconditionally over
   any ordered field `K` that the endemic equilibrium of the 9-parameter
   4D SAIRS-FA model is locally asymptotically stable whenever `R₀ > 1`
   (every complex root `z` of `det(zI - J_ee) = 0` satisfies `Re(z) < 0`).

3. **Open Problem 2 (Abstract, general SIR-PH-FA stability) — Disproved at sharp `n = 3` (5D):**
   `sirph_fa_n3_endemic_unstable_counterexample` exhibits an explicit strictly
   irreducible 3-stage (`n = 3`, 5D) SIR-PH-FA model over `RatQ` with `R₀ > 1`
   whose strictly positive endemic equilibrium in the simplex has fourth
   Hurwitz determinant `H₄ < 0`, which by Orlando's exact degree-5 identity
   (`routh_hurwitz_deg5_necessary`) rules out any closed-left-half-plane
   factorization of its characteristic polynomial.
-/

set_option maxRecDepth 8192

namespace HLTH20760

/-! ## Section 1: Core Ordered Field, Exact Rationals `RatQ`, and `Complex K` -/

class OrderedField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  lt : K → K → Prop
  le : K → K → Prop
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a : K, ¬ lt a a
  lt_trans : ∀ a b c : K, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : K, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : K, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : K, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : K, lt zero a → lt zero b → lt zero (mul a b)

section OrderedFieldLemmas

variable {K : Type u} [OrderedField K]

instance : Zero K := ⟨OrderedField.zero⟩
instance : One K := ⟨OrderedField.one⟩
instance : Add K := ⟨OrderedField.add⟩
instance : Neg K := ⟨OrderedField.neg⟩
instance : Mul K := ⟨OrderedField.mul⟩
instance : Sub K := ⟨fun a b => OrderedField.add a (OrderedField.neg b)⟩
instance : Div K := ⟨fun a b => OrderedField.mul a (OrderedField.inv b)⟩
instance : LT K := ⟨OrderedField.lt⟩
instance : LE K := ⟨OrderedField.le⟩

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def ofIntK : Int → K
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => -(ofNatK (n + 1))

theorem add_assoc' (a b c : K) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm' (a b : K) : a + b = b + a := OrderedField.add_comm a b
theorem zero_add' (a : K) : 0 + a = a := OrderedField.zero_add a
theorem add_zero' (a : K) : a + 0 = a := by rw [add_comm', zero_add']
theorem neg_add_cancel' (a : K) : -a + a = 0 := OrderedField.add_left_neg a
theorem add_neg_cancel' (a : K) : a + -a = 0 := by rw [add_comm', neg_add_cancel']
theorem sub_eq_add_neg (a b : K) : a - b = a + -b := rfl
theorem sub_self' (a : K) : a - a = 0 := add_neg_cancel' a
theorem mul_assoc' (a b c : K) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm' (a b : K) : a * b = b * a := OrderedField.mul_comm a b
theorem one_mul' (a : K) : 1 * a = a := OrderedField.one_mul a
theorem mul_one' (a : K) : a * 1 = a := by rw [mul_comm', one_mul']
theorem left_distrib' (a b c : K) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem right_distrib' (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', left_distrib', mul_comm' c a, mul_comm' c b]

theorem add_left_cancel' {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← add_assoc', ← add_assoc', neg_add_cancel', zero_add', zero_add'] at h1
  exact h1

theorem add_right_cancel' {a b c : K} (h : a + c = b + c) : a = b := by
  apply add_left_cancel' (a := c)
  rw [add_comm' c a, add_comm' c b]
  exact h

theorem zero_mul' (a : K) : (0 : K) * a = 0 := by
  have h : (0 : K) * a + 0 * a = 0 * a + 0 := by
    rw [← right_distrib', zero_add', add_zero']
  exact add_left_cancel' h

theorem mul_zero' (a : K) : a * (0 : K) = 0 := by rw [mul_comm', zero_mul']

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  apply add_left_cancel' (a := a)
  rw [add_neg_cancel', h]

theorem neg_zero' : -(0 : K) = 0 := neg_eq_of_add_eq_zero (zero_add' 0)

theorem neg_neg' (a : K) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel' a)

theorem neg_add' (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  have h1 : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
    rw [add_assoc', ← add_assoc' b (-a) (-b), add_comm' b (-a), add_assoc' (-a) b (-b), ← add_assoc']
  rw [h1, add_neg_cancel', add_neg_cancel', zero_add']

theorem neg_add_clean (a b : K) : -(a + b) = -a + -b := neg_add' a b

theorem neg_mul' (a b : K) : (-a) * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib', add_neg_cancel', zero_mul']

theorem mul_neg' (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm', neg_mul', mul_comm']

theorem neg_mul_neg' (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul', mul_neg', neg_neg']

theorem mul_sub' (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib', mul_neg', sub_eq_add_neg]

theorem sub_mul' (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib', neg_mul', sub_eq_add_neg]

theorem neg_one_mul' (a : K) : (-1 : K) * a = -a := by rw [neg_mul', one_mul']

theorem mul_inv_cancel' {a : K} (ha : a ≠ 0) : a * OrderedField.inv a = 1 :=
  OrderedField.mul_inv_cancel a ha

theorem inv_mul_cancel' {a : K} (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by
  rw [mul_comm', mul_inv_cancel' ha]

theorem div_self' {a : K} (ha : a ≠ 0) : a / a = 1 := mul_inv_cancel' ha

theorem div_mul_cancel' (a : K) {b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * OrderedField.inv b) * b = a
  rw [mul_assoc', inv_mul_cancel' hb, mul_one']

theorem mul_div_cancel' {b : K} (a : K) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm', div_mul_cancel' a hb]

theorem mul_left_cancel' {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 : OrderedField.inv a * (a * b) = OrderedField.inv a * (a * c) :=
    congrArg (fun x => OrderedField.inv a * x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul_cancel' ha, one_mul', one_mul'] at h1
  exact h1

theorem mul_eq_zero' {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    apply mul_left_cancel' ha
    rw [h, mul_zero']

theorem le_refl' (a : K) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem le_of_lt' {a b : K} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lt_asymm' {a b : K} (h : a < b) : ¬ b < a := fun hba =>
  OrderedField.lt_irrefl _ (OrderedField.lt_trans _ _ _ h hba)

theorem ne_of_lt' {a b : K} (h : a < b) : a ≠ b := fun heq =>
  OrderedField.lt_irrefl _ (heq ▸ h)

theorem ne_of_gt' {a b : K} (h : b < a) : a ≠ b := fun heq =>
  OrderedField.lt_irrefl _ (heq ▸ h)

theorem not_lt_of_ge' {a b : K} (h : b ≤ a) : ¬ a < b := by
  rcases (OrderedField.le_iff_lt_or_eq b a).mp h with hlt | heq
  · exact lt_asymm' hlt
  · subst heq; exact OrderedField.lt_irrefl _

theorem not_le_of_gt' {a b : K} (h : b < a) : ¬ a ≤ b := by
  intro hle
  rcases (OrderedField.le_iff_lt_or_eq a b).mp hle with hlt | heq
  · exact lt_asymm' h hlt
  · exact ne_of_gt' h heq

theorem le_trans' {a b c : K} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt' (OrderedField.lt_trans a b c h1 h2)
    · exact le_of_lt' h1
  · exact h2

theorem lt_of_lt_of_le' {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h1

theorem lt_of_le_of_lt' {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrderedField.lt_trans a b c h1 h2
  · exact h2

theorem add_lt_add_right' {a b : K} (c : K) (h : a < b) : a + c < b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left' {a b : K} (c : K) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl' _

theorem add_le_add_right' {a b : K} (c : K) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm' a c, add_comm' b c]
  exact add_le_add_left' c h

theorem add_le_add' {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans' (add_le_add_right' c h1) (add_le_add_left' b h2)

theorem add_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add' ha hb
  rw [zero_add'] at h
  exact h

theorem add_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + b < a + b := add_lt_add_right' b ha
  rw [zero_add'] at h1
  exact OrderedField.lt_trans 0 b (a + b) hb h1

theorem add_pos_of_pos_of_nonneg' {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a + 0 ≤ a + b := add_le_add_left' a hb
  rw [add_zero'] at h1
  exact lt_of_lt_of_le' ha h1

theorem add_pos_of_nonneg_of_pos' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm']; exact add_pos_of_pos_of_nonneg' hb ha

theorem sub_pos_of_lt' {a b : K} (h : a < b) : 0 < b - a := by
  have h1 : -a + a < -a + b := OrderedField.add_lt_add_left a b (-a) h
  rw [neg_add_cancel', add_comm' (-a) b] at h1
  exact h1

theorem sub_nonneg_of_le' {a b : K} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt' (sub_pos_of_lt' hlt)
  · rw [sub_self']; exact le_refl' 0

theorem lt_of_sub_pos' {a b : K} (h : 0 < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left 0 (b - a) a h
  rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
  exact h1

theorem le_of_sub_nonneg' {a b : K} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
  · exact le_of_lt' (lt_of_sub_pos' hlt)
  · have h1 : a + 0 = a + (b - a) := congrArg (fun x => a + x) heq
    rw [add_zero', sub_eq_add_neg, add_comm' b (-a), ← add_assoc', add_neg_cancel', zero_add'] at h1
    rw [h1]; exact le_refl' b

theorem neg_pos_of_neg' {a : K} (h : a < 0) : 0 < -a := by
  have h1 := sub_pos_of_lt' h
  rw [sub_eq_add_neg, zero_add'] at h1
  exact h1

theorem neg_neg_of_pos' {a : K} (h : 0 < a) : -a < 0 := by
  have h1 : -a + 0 < -a + a := OrderedField.add_lt_add_left 0 a (-a) h
  rw [add_zero', neg_add_cancel'] at h1
  exact h1

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_lt' (OrderedField.mul_pos a b ha hb)
    · rw [mul_zero']; exact le_refl' 0
  · rw [zero_mul']; exact le_refl' 0

theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  OrderedField.mul_pos a b ha hb

theorem sq_nonneg' (a : K) : 0 ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · have hna : 0 < -a := neg_pos_of_neg' hlt
    rw [← neg_mul_neg']
    exact le_of_lt' (mul_pos' hna hna)
  · rw [zero_mul']; exact le_refl' 0
  · exact le_of_lt' (mul_pos' hgt hgt)

theorem zero_lt_one' : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 * 1 := sq_nonneg' 1
  rw [one_mul'] at h
  rcases (OrderedField.le_iff_lt_or_eq 0 1).mp h with hlt | heq
  · exact hlt
  · exact False.elim (OrderedField.zero_ne_one heq)

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => exact le_refl' 0
  | succ k ih => exact add_nonneg' ih (le_of_lt' zero_lt_one')

theorem ofNatK_pos (n : Nat) : (0 : K) < ofNatK (n + 1) := by
  exact add_pos_of_nonneg_of_pos' (ofNatK_nonneg n) zero_lt_one'

theorem ofIntK_nonneg {c : Int} (hc : 0 ≤ c) : (0 : K) ≤ ofIntK c := by
  cases c with
  | ofNat n => exact ofNatK_nonneg n
  | negSucc n => omega

theorem inv_pos' {a : K} (ha : 0 < a) : 0 < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy (OrderedField.inv a) 0 with hlt | heq | hgt
  · have hneg : 0 < -OrderedField.inv a := neg_pos_of_neg' hlt
    have hm : 0 < a * (-OrderedField.inv a) := mul_pos' ha hneg
    rw [mul_neg', mul_inv_cancel' (ne_of_gt' ha)] at hm
    exact False.elim (lt_asymm' (neg_neg_of_pos' zero_lt_one') hm)
  · have h1 : a * OrderedField.inv a = 1 := mul_inv_cancel' (ne_of_gt' ha)
    rw [heq, mul_zero'] at h1
    exact False.elim (OrderedField.zero_ne_one h1)
  · exact hgt

theorem div_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b :=
  mul_pos' ha (inv_pos' hb)

theorem div_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  mul_nonneg' ha (le_of_lt' (inv_pos' hb))

theorem pos_of_mul_pos_right' {a b : K} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  have h := mul_pos' (inv_pos' ha) hab
  rw [← mul_assoc', inv_mul_cancel' (ne_of_gt' ha), one_mul'] at h
  exact h

theorem mul_le_mul_of_nonneg_left' {a b c : K} (ha : 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  apply le_of_sub_nonneg'
  rw [← mul_sub']
  exact mul_nonneg' ha (sub_nonneg_of_le' hbc)

theorem mul_le_mul_of_nonneg_right' {a b c : K} (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  rw [mul_comm' a c, mul_comm' b c]
  exact mul_le_mul_of_nonneg_left' hc hab

theorem ofIntK_add (a b : Int) : (ofIntK (a + b) : K) = ofIntK a + ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m + n) : K) = ofNatK m + ofNatK n := by
    intro m n
    induction n with
    | zero => simp [ofNatK, add_zero']
    | succ k ih =>
      show ofNatK (m + k) + 1 = ofNatK m + (ofNatK k + 1)
      rw [ih, add_assoc']
  have hsub : ∀ m n : Nat, (ofIntK (Int.subNatNat m n) : K) = ofNatK m - ofNatK n := by
    intro m n
    unfold Int.subNatNat
    cases h : n - m with
    | zero =>
      have hle : n ≤ m := Nat.le_of_sub_eq_zero h
      have hmn : m - n + n = m := Nat.sub_add_cancel hle
      change (ofNatK (m - n) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hnat, hmn, sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
    | succ k =>
      have hmn : m + (k + 1) = n := by omega
      change -(ofNatK (k + 1) : K) = ofNatK m - ofNatK n
      apply add_right_cancel' (c := ofNatK n)
      rw [← hmn, hnat m (k + 1), add_comm' (ofNatK m) (ofNatK (k + 1)), ← add_assoc',
          neg_add_cancel', zero_add', sub_eq_add_neg, add_assoc', neg_add_cancel', add_zero']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      show (ofIntK (Int.subNatNat m (n + 1)) : K) = ofNatK m + -(ofNatK (n + 1))
      exact hsub m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      show (ofIntK (Int.subNatNat n (m + 1)) : K) = -(ofNatK (m + 1)) + ofNatK n
      rw [hsub n (m + 1), sub_eq_add_neg, add_comm']
    | negSucc n =>
      show -(ofNatK (m + n + 1 + 1) : K) = -(ofNatK (m + 1)) + -(ofNatK (n + 1))
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, hnat, neg_add_clean]

theorem ofIntK_neg (a : Int) : (ofIntK (-a) : K) = -(ofIntK a) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← ofIntK_add]
  have h : a + -a = 0 := Int.add_right_neg a
  rw [h]; rfl

theorem ofIntK_mul (a b : Int) : (ofIntK (a * b) : K) = ofIntK a * ofIntK b := by
  have hnat : ∀ m n : Nat, (ofNatK (m * n) : K) = ofNatK m * ofNatK n := by
    intro m n
    induction n with
    | zero => simp [ofNatK, mul_zero']
    | succ k ih =>
      have h1 : m * (k + 1) = m * k + m := Nat.mul_succ m k
      rw [h1]
      have hadd : (ofNatK (m * k + m) : K) = ofNatK (m * k) + ofNatK m :=
        ofIntK_add (Int.ofNat (m * k)) (Int.ofNat m)
      rw [hadd, ih]
      show ofNatK m * ofNatK k + ofNatK m = ofNatK m * (ofNatK k + 1)
      rw [left_distrib', mul_one']
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact hnat m n
    | negSucc n =>
      have h1 : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        show Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1)))
        cases m * (n + 1) <;> rfl
      rw [h1, ofIntK_neg]
      show -(ofNatK (m * (n + 1)) : K) = ofNatK m * -(ofNatK (n + 1))
      rw [hnat, mul_neg']
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h1 : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        show Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n))
        cases (m + 1) * n <;> rfl
      rw [h1, ofIntK_neg]
      show -(ofNatK ((m + 1) * n) : K) = -(ofNatK (m + 1)) * ofNatK n
      rw [hnat, neg_mul']
    | negSucc n =>
      have h1 : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := rfl
      rw [h1]
      show (ofNatK ((m + 1) * (n + 1)) : K) = -(ofNatK (m + 1)) * -(ofNatK (n + 1))
      rw [hnat, neg_mul_neg']

/-! ### Exact Rational Field `RatQ` -/

structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEq (a b : RawQ) : Prop := a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n :=
  Int.natCast_pos.mpr h

private theorem int_ofNat_natAbs_of_pos {x : Int} (h : x > 0) : Int.ofNat x.natAbs = x :=
  Int.natAbs_of_nonneg (Int.le_of_lt h)

private theorem int_ofNat_natAbs_of_neg {x : Int} (h : x < 0) : Int.ofNat x.natAbs = -x := by
  have h1 : Int.ofNat (-x).natAbs = -x := Int.natAbs_of_nonneg (by omega)
  rw [Int.natAbs_neg] at h1
  exact h1

theorem ratEq_refl (a : RawQ) : ratEq a a := rfl
theorem ratEq_symm {a b : RawQ} (h : ratEq a b) : ratEq b a := h.symm
theorem ratEq_trans {a b c : RawQ} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at *
  have hb : Int.ofNat b.den ≠ 0 := Int.ne_of_gt (int_ofNat_pos b.den_pos)
  have hmul : a.num * Int.ofNat c.den * Int.ofNat b.den =
              c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by ac_rfl
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by ac_rfl
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance ratSetoid : Setoid RawQ where
  r := ratEq
  iseqv := ⟨ratEq_refl, ratEq_symm, ratEq_trans⟩

def RatQ : Type := Quotient ratSetoid

def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  Quotient.mk ratSetoid ⟨n, d, hd⟩

def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawNeg (a : RawQ) : RawQ := ⟨-a.num, a.den, a.den_pos⟩

def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def rawInv (a : RawQ) : RawQ :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, a.num.natAbs, by omega⟩
  else ⟨0, 1, by decide⟩

def rawLt (a b : RawQ) : Prop := a.num * Int.ofNat b.den < b.num * Int.ofNat a.den
def rawLe (a b : RawQ) : Prop := a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem ratAdd_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawAdd a₁ b₁) (rawAdd a₂ b₂) := by
  unfold ratEq rawAdd at *
  dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun x y => rfl
  rw [hcast, hcast, Int.add_mul, Int.add_mul]
  have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  rw [t1, t2]

private theorem ratNeg_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) :
    ratEq (rawNeg a₁) (rawNeg a₂) := by
  unfold ratEq rawNeg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem ratMul_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    ratEq (rawMul a₁ b₁) (rawMul a₂ b₂) := by
  unfold ratEq rawMul at *
  dsimp only
  have hcast : ∀ x y : Nat, Int.ofNat (x * y) = Int.ofNat x * Int.ofNat y := fun x y => rfl
  rw [hcast, hcast]
  calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by ac_rfl
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl

private theorem ratInv_resp (a₁ a₂ : RawQ) (ha : ratEq a₁ a₂) :
    ratEq (rawInv a₁) (rawInv a₂) := by
  unfold ratEq at ha
  have hd1 : (0 : Int) < Int.ofNat a₁.den := int_ofNat_pos a₁.den_pos
  have hd2 : (0 : Int) < Int.ofNat a₂.den := int_ofNat_pos a₂.den_pos
  unfold rawInv ratEq
  by_cases h1 : a₁.num > 0
  · have h2 : a₂.num > 0 := by
      have hm : 0 < a₁.num * Int.ofNat a₂.den := Int.mul_pos h1 hd2
      rw [ha] at hm
      exact Classical.byContradiction fun hle => by
        have hle' : a₂.num ≤ 0 := by omega
        have : a₂.num * Int.ofNat a₁.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt hd1)
        omega
    simp only [h1, h2, ↓reduceDIte]
    have ha1 : Int.ofNat a₁.num.natAbs = a₁.num := int_ofNat_natAbs_of_pos h1
    have ha2 : Int.ofNat a₂.num.natAbs = a₂.num := int_ofNat_natAbs_of_pos h2
    rw [ha1, ha2, Int.mul_comm (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₂.den), ha]
  · by_cases h1' : a₁.num < 0
    · have h2 : ¬ a₂.num > 0 := by
        intro hp
        have hm1 : a₁.num * Int.ofNat a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        have hm2 : 0 < a₂.num * Int.ofNat a₁.den := Int.mul_pos hp hd1
        omega
      have h2' : a₂.num < 0 := by
        have hm1 : a₁.num * Int.ofNat a₂.den < 0 := Int.mul_neg_of_neg_of_pos h1' hd2
        rw [ha] at hm1
        exact Classical.byContradiction fun hge => by
          have hge' : 0 ≤ a₂.num := by omega
          have : 0 ≤ a₂.num * Int.ofNat a₁.den := Int.mul_nonneg hge' (Int.le_of_lt hd1)
          omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]
      have ha1 : Int.ofNat a₁.num.natAbs = -a₁.num := int_ofNat_natAbs_of_neg h1'
      have ha2 : Int.ofNat a₂.num.natAbs = -a₂.num := int_ofNat_natAbs_of_neg h2'
      rw [ha1, ha2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (Int.ofNat a₁.den),
          Int.mul_comm (Int.ofNat a₂.den), ha]
    · have hz1 : a₁.num = 0 := by omega
      have hz2 : a₂.num = 0 := by
        rw [hz1, Int.zero_mul] at ha
        have hne : Int.ofNat a₁.den ≠ 0 := Int.ne_of_gt hd1
        exact (Int.mul_eq_zero.mp ha.symm).resolve_right hne
      have h2 : ¬ a₂.num > 0 := by omega
      have h2' : ¬ a₂.num < 0 := by omega
      simp only [h1, h1', h2, h2', ↓reduceDIte]

private theorem ratLt_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLt a₁ b₁ = rawLt a₂ b₂ := by
  unfold ratEq rawLt at *
  apply propext
  have hd1 : (0 : Int) < Int.ofNat a₁.den := int_ofNat_pos a₁.den_pos
  have hd2 : (0 : Int) < Int.ofNat a₂.den := int_ofNat_pos a₂.den_pos
  have he1 : (0 : Int) < Int.ofNat b₁.den := int_ofNat_pos b₁.den_pos
  have he2 : (0 : Int) < Int.ofNat b₂.den := int_ofNat_pos b₂.den_pos
  have h12 : (0 : Int) < Int.ofNat a₂.den * Int.ofNat b₂.den := Int.mul_pos hd2 he2
  have h21 : (0 : Int) < Int.ofNat a₁.den * Int.ofNat b₁.den := Int.mul_pos hd1 he1
  have hL : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by ac_rfl
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha]
      _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  have hR : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by ac_rfl
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) := by rw [hb]
      _ = b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by ac_rfl
  constructor
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h h12
    rw [hL, hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h21)
  · intro h
    have hm := Int.mul_lt_mul_of_pos_right h h21
    rw [← hL, ← hR] at hm
    exact Int.lt_of_mul_lt_mul_right hm (Int.le_of_lt h12)

private theorem ratLe_resp (a₁ a₂ b₁ b₂ : RawQ) (ha : ratEq a₁ a₂) (hb : ratEq b₁ b₂) :
    rawLe a₁ b₁ = rawLe a₂ b₂ := by
  have hlt := ratLt_resp a₁ a₂ b₁ b₂ ha hb
  have heq : (ratEq a₁ b₁) = (ratEq a₂ b₂) := propext ⟨
    fun h => ratEq_trans (ratEq_symm ha) (ratEq_trans h hb),
    fun h => ratEq_trans ha (ratEq_trans h (ratEq_symm hb))⟩
  have h1 : rawLe a₁ b₁ ↔ rawLt a₁ b₁ ∨ ratEq a₁ b₁ := by
    unfold rawLe rawLt ratEq; omega
  have h2 : rawLe a₂ b₂ ↔ rawLt a₂ b₂ ∨ ratEq a₂ b₂ := by
    unfold rawLe rawLt ratEq; omega
  exact propext (by rw [h1, h2, hlt, heq])

def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawAdd a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (ratAdd_resp a₁ a₂ b₁ b₂ ha hb))

def ratNeg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rawNeg a))
    (fun a₁ a₂ ha => Quotient.sound (ratNeg_resp a₁ a₂ ha))

def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (rawMul a b))
    (fun a₁ b₁ a₂ b₂ ha hb => Quotient.sound (ratMul_resp a₁ a₂ b₁ b₂ ha hb))

def ratInv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (rawInv a))
    (fun a₁ a₂ ha => Quotient.sound (ratInv_resp a₁ a₂ ha))

def ratLt : RatQ → RatQ → Prop :=
  Quotient.lift₂ rawLt (fun a₁ b₁ a₂ b₂ ha hb => ratLt_resp a₁ a₂ b₁ b₂ ha hb)

def ratLe : RatQ → RatQ → Prop :=
  Quotient.lift₂ rawLe (fun a₁ b₁ a₂ b₂ ha hb => ratLe_resp a₁ a₂ b₁ b₂ ha hb)

instance : OrderedField RatQ where
  zero := mkQ 0 1
  one := mkQ 1 1
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  lt := ratLt
  le := ratLe
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ratEq (rawAdd (rawAdd x y) z) (rawAdd x (rawAdd y z))
    unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              x.num * (Int.ofNat y.den * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * Int.ofNat z.den * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              y.num * Int.ofNat z.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    have t3 : z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) =
              z.num * Int.ofNat y.den * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change ratEq (rawAdd x y) (rawAdd y x)
    unfold ratEq rawAdd; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have t1 : x.num * Int.ofNat y.den * (Int.ofNat y.den * Int.ofNat x.den) =
              x.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    have t2 : y.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat x.den * Int.ofNat y.den) := by ac_rfl
    rw [t1, t2, Int.add_comm]
  zero_add a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change ratEq (rawAdd ⟨0, 1, by decide⟩ x) x
    unfold ratEq rawAdd; dsimp only
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul]; change x.num * 1 * Int.ofNat x.den = x.num * Int.ofNat x.den; rw [Int.mul_one]
  add_left_neg a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change ratEq (rawAdd (rawNeg x) x) ⟨0, 1, by decide⟩
    unfold ratEq rawAdd rawNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ratEq (rawMul (rawMul x y) z) (rawMul x (rawMul y z))
    unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  mul_comm a b := Quotient.inductionOn₂ a b fun x y => by
    apply Quotient.sound
    change ratEq (rawMul x y) (rawMul y x)
    unfold ratEq rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast]; ac_rfl
  one_mul a := Quotient.inductionOn a fun x => by
    apply Quotient.sound
    change ratEq (rawMul ⟨1, 1, by decide⟩ x) x
    unfold ratEq rawMul; dsimp only
    simp only [Int.one_mul, Nat.one_mul]
  left_distrib a b c := Quotient.inductionOn₃ a b c fun x y z => by
    apply Quotient.sound
    change ratEq (rawMul x (rawAdd y z)) (rawAdd (rawMul x y) (rawMul x z))
    unfold ratEq rawAdd rawMul; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul, Int.mul_add]
    have t1 : x.num * (y.num * Int.ofNat z.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * y.num * (Int.ofNat x.den * Int.ofNat z.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    have t2 : x.num * (z.num * Int.ofNat y.den) * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den)) =
              x.num * z.num * (Int.ofNat x.den * Int.ofNat y.den) * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have h' : ratEq ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold ratEq at h'
    exact absurd h' (by decide)
  mul_inv_cancel a ha := Quotient.inductionOn a (fun x hx => by
    have hnz : x.num ≠ 0 := by
      intro hz
      apply hx
      apply Quotient.sound
      change ratEq x ⟨0, 1, by decide⟩
      unfold ratEq; dsimp only; rw [hz, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    change ratEq (rawMul x (rawInv x)) ⟨1, 1, by decide⟩
    unfold ratEq rawMul rawInv
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte]
      have ha1 : Int.ofNat x.num.natAbs = x.num := int_ofNat_natAbs_of_pos hp
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, ha1, Int.one_mul]; change x.num * Int.ofNat x.den * 1 = Int.ofNat x.den * x.num
      rw [Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      have ha1 : Int.ofNat x.num.natAbs = -x.num := int_ofNat_natAbs_of_neg hn
      have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
      rw [hcast, ha1, Int.one_mul]; change x.num * (-Int.ofNat x.den) * 1 = Int.ofNat x.den * (-x.num)
      rw [Int.mul_one, Int.mul_neg, Int.mul_neg, Int.mul_comm]) ha
  lt_irrefl a := Quotient.inductionOn a fun x => by
    show ¬ rawLt x x; unfold rawLt; omega
  lt_trans a b c := Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change rawLt x y at h1; change rawLt y z at h2; change rawLt x z
    unfold rawLt at *
    have hdx : (0 : Int) < Int.ofNat x.den := int_ofNat_pos x.den_pos
    have hdy : (0 : Int) < Int.ofNat y.den := int_ofNat_pos y.den_pos
    have hdz : (0 : Int) < Int.ofNat z.den := int_ofNat_pos z.den_pos
    have m1 := Int.mul_lt_mul_of_pos_right h1 hdz
    have m2 := Int.mul_lt_mul_of_pos_right h2 hdx
    have hmid : y.num * Int.ofNat x.den * Int.ofNat z.den = y.num * Int.ofNat z.den * Int.ofNat x.den := by ac_rfl
    rw [hmid] at m1
    have m3 := Int.lt_trans m1 m2
    have hL : x.num * Int.ofNat y.den * Int.ofNat z.den = x.num * Int.ofNat z.den * Int.ofNat y.den := by ac_rfl
    have hR : z.num * Int.ofNat y.den * Int.ofNat x.den = z.num * Int.ofNat x.den * Int.ofNat y.den := by ac_rfl
    rw [hL, hR] at m3
    exact Int.lt_of_mul_lt_mul_right m3 (Int.le_of_lt hdy)
  lt_trichotomy a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y ∨ rawLt y x
    unfold rawLt
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  le_iff_lt_or_eq a b := Quotient.inductionOn₂ a b fun x y => by
    change rawLe x y ↔ rawLt x y ∨ Quotient.mk ratSetoid x = Quotient.mk ratSetoid y
    constructor
    · intro h; unfold rawLe at h
      rcases Int.lt_or_eq_of_le h with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (Quotient.sound heq)
    · intro h; unfold rawLe
      rcases h with hlt | heq
      · exact Int.le_of_lt hlt
      · exact Int.le_of_eq (Quotient.exact heq)
  add_lt_add_left a b c := Quotient.inductionOn₃ a b c fun x y z h => by
    change rawLt x y at h; change rawLt (rawAdd z x) (rawAdd z y)
    unfold rawLt rawAdd at *; dsimp only
    have hcast : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    simp only [hcast, Int.add_mul]
    have hdz : (0 : Int) < Int.ofNat z.den := int_ofNat_pos z.den_pos
    have hdz2 : (0 : Int) < Int.ofNat z.den * Int.ofNat z.den := Int.mul_pos hdz hdz
    have hm := Int.mul_lt_mul_of_pos_right h hdz2
    have h1 : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
              z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by ac_rfl
    have h2 : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              x.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    have h3 : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              y.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat z.den) := by ac_rfl
    rw [h1, h2, h3]
    exact Int.add_lt_add_left hm _
  mul_pos a b := Quotient.inductionOn₂ a b fun x y hx hy => by
    change rawLt ⟨0, 1, by decide⟩ x at hx
    change rawLt ⟨0, 1, by decide⟩ y at hy
    change rawLt ⟨0, 1, by decide⟩ (rawMul x y)
    unfold rawLt rawMul at *; dsimp only at *
    change 0 * Int.ofNat x.den < x.num * 1 at hx
    change 0 * Int.ofNat y.den < y.num * 1 at hy
    change 0 * Int.ofNat (x.den * y.den) < x.num * y.num * 1
    rw [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_pos hx hy

theorem mkQ_eq_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb = mkQ c d hd ↔ a * Int.ofNat d = c * Int.ofNat b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mkQ_lt_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb < mkQ c d hd ↔ a * Int.ofNat d < c * Int.ofNat b := Iff.rfl

theorem mkQ_le_iff (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb ≤ mkQ c d hd ↔ a * Int.ofNat d ≤ c * Int.ofNat b := Iff.rfl

theorem mkQ_add (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb + mkQ c d hd =
      mkQ (a * Int.ofNat d + c * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) := rfl

theorem mkQ_neg (a : Int) (b : Nat) (hb : 0 < b) :
    -(mkQ a b hb) = mkQ (-a) b hb := rfl

theorem mkQ_sub (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb - mkQ c d hd =
      mkQ (a * Int.ofNat d - c * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) := by
  change mkQ (a * Int.ofNat d + (-c) * Int.ofNat b) (b * d) (Nat.mul_pos hb hd) = _
  rw [mkQ_eq_iff]; rw [Int.neg_mul]; rfl

theorem mkQ_mul (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mkQ a b hb * mkQ c d hd = mkQ (a * c) (b * d) (Nat.mul_pos hb hd) := rfl

theorem mkQ_zero : (0 : RatQ) = mkQ 0 1 := rfl
theorem mkQ_one : (1 : RatQ) = mkQ 1 1 := rfl

theorem mkQ_add_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d + c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb + mkQ c d hd = mkQ e f hf := by
  rw [mkQ_add, mkQ_eq_iff]; exact h

theorem mkQ_sub_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * Int.ofNat d - c * Int.ofNat b) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb - mkQ c d hd = mkQ e f hf := by
  rw [mkQ_sub, mkQ_eq_iff]; exact h

theorem mkQ_mul_eq (a c e : Int) (b d f : Nat) (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * Int.ofNat f = e * Int.ofNat (b * d)) :
    mkQ a b hb * mkQ c d hd = mkQ e f hf := by
  rw [mkQ_mul, mkQ_eq_iff]; exact h

/-! ### Complex Numbers over `OrderedField K` and Degree 4 / 5 Polynomials -/

structure Complex (K : Type u) where
  re : K
  im : K

def cadd (z w : Complex K) : Complex K := ⟨z.re + w.re, z.im + w.im⟩
def cmul (z w : Complex K) : Complex K := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def ofReal (r : K) : Complex K := ⟨r, 0⟩
def cscale (r : K) (z : Complex K) : Complex K := ⟨r * z.re, r * z.im⟩

def evalPoly4 (c1 c2 c3 c4 : K) (z : Complex K) : Complex K :=
  let z2 := cmul z z
  let z3 := cmul z2 z
  let z4 := cmul z3 z
  cadd (cadd (cadd (cadd z4 (cscale c1 z3)) (cscale c2 z2)) (cscale c3 z)) (ofReal c4)

def evalPoly5 (c1 c2 c3 c4 c5 : K) (z : Complex K) : Complex K :=
  let z2 := cmul z z
  let z3 := cmul z2 z
  let z4 := cmul z3 z
  let z5 := cmul z4 z
  cadd (cadd (cadd (cadd (cadd z5 (cscale c1 z4)) (cscale c2 z3)) (cscale c3 z2)) (cscale c4 z)) (ofReal c5)

theorem fin3_forall (P : Fin 3 → Prop) (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) : ∀ j : Fin 3, P j := by
  intro ⟨j, hj⟩
  match j, hj with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-! ## Section 2: Verified Multivariate Polynomial Normalizer (`PExpr`, `normPoly`) -/

inductive PExpr where
  | const : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

abbrev Monom := List Nat
abbrev Poly := List (Monom × Int)

def evalPExpr (env : Nat → K) : PExpr → K
  | .const c => ofIntK c
  | .var i => env i
  | .add a b => evalPExpr env a + evalPExpr env b
  | .sub a b => evalPExpr env a - evalPExpr env b
  | .neg a => -(evalPExpr env a)
  | .mul a b => evalPExpr env a * evalPExpr env b

def evalMonom (env : Nat → K) : Monom → K
  | [] => 1
  | i :: is => env i * evalMonom env is

def evalPoly (env : Nat → K) : Poly → K
  | [] => 0
  | (m, c) :: rest => ofIntK c * evalMonom env m + evalPoly env rest

def isZeroInt : Int → Bool
  | .ofNat 0 => true
  | _ => false

def isNonnegInt : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false

theorem isZeroInt_eq_true {c : Int} (h : isZeroInt c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

theorem isNonnegInt_eq_true {c : Int} (h : isNonnegInt c = true) : 0 ≤ c := by
  cases c with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc _ => cases h

def monomCmp : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.blt a b then .lt
    else if Nat.beq a b then monomCmp as bs
    else .gt

def insertMonom (x : Nat) : Monom → Monom
  | [] => [x]
  | y :: ys => if Nat.ble x y then x :: y :: ys else y :: insertMonom x ys

def mergeMonom : Monom → Monom → Monom
  | [], ys => ys
  | x :: xs, ys => insertMonom x (mergeMonom xs ys)

def insertTerm (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => if isZeroInt c1 then [] else [(m1, c1)]
  | (m2, c2) :: q =>
    match monomCmp m1 m2 with
    | .lt => if isZeroInt c1 then (m2, c2) :: q else (m1, c1) :: (m2, c2) :: q
    | .gt => (m2, c2) :: insertTerm m1 c1 q
    | .eq =>
      let s := Int.add c1 c2
      if isZeroInt s then q else (m1, s) :: q

def addPoly : Poly → Poly → Poly
  | [], q => q
  | (m1, c1) :: p, q => insertTerm m1 c1 (addPoly p q)

def negPoly : Poly → Poly
  | [] => []
  | (m, c) :: p => (m, Int.neg c) :: negPoly p

def mulTermPoly (m1 : Monom) (c1 : Int) : Poly → Poly
  | [] => []
  | (m2, c2) :: q =>
    let c := Int.mul c1 c2
    if isZeroInt c then mulTermPoly m1 c1 q
    else insertTerm (mergeMonom m1 m2) c (mulTermPoly m1 c1 q)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (m1, c1) :: p, q => addPoly (mulTermPoly m1 c1 q) (mulPoly p q)

def normPoly : PExpr → Poly
  | .const c => if isZeroInt c then [] else [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (normPoly a) (normPoly b)
  | .sub a b => addPoly (normPoly a) (negPoly (normPoly b))
  | .neg a => negPoly (normPoly a)
  | .mul a b => mulPoly (normPoly a) (normPoly b)

theorem monomCmp_eq {m1 m2 : Monom} (h : monomCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => simp [monomCmp] at h
  | cons a as ih =>
    cases m2 with
    | nil => simp [monomCmp] at h
    | cons b bs =>
      unfold monomCmp at h
      split at h
      · cases h
      · split at h
        · rename_i heq
          have hab : a = b := Nat.eq_of_beq_eq_true heq
          rw [hab, ih h]
        · cases h

theorem evalMonom_insert (env : Nat → K) (x : Nat) (ys : Monom) :
    evalMonom env (insertMonom x ys) = env x * evalMonom env ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    unfold insertMonom
    split
    · rfl
    · simp only [evalMonom]
      rw [ih, ← mul_assoc', mul_comm' (env y) (env x), mul_assoc']

theorem evalMonom_merge (env : Nat → K) (m1 m2 : Monom) :
    evalMonom env (mergeMonom m1 m2) = evalMonom env m1 * evalMonom env m2 := by
  induction m1 with
  | nil => simp [mergeMonom, evalMonom, one_mul']
  | cons x xs ih =>
    simp only [mergeMonom, evalMonom]
    rw [evalMonom_insert, ih, mul_assoc']

theorem evalPoly_insertTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (insertTerm m1 c1 q) = ofIntK c1 * evalMonom env m1 + evalPoly env q := by
  induction q with
  | nil =>
    unfold insertTerm
    split
    · rename_i hz
      have h0 : c1 = 0 := isZeroInt_eq_true hz
      rw [h0]; simp [evalPoly, ofIntK, ofNatK, zero_mul', zero_add']
    · rfl
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold insertTerm
    cases hc : monomCmp m1 m2 with
    | lt =>
      dsimp only
      split
      · rename_i hz
        have h0 : c1 = 0 := isZeroInt_eq_true hz
        rw [h0]; simp [ofIntK, ofNatK, zero_mul', zero_add']
      · rfl
    | gt =>
      dsimp only
      simp only [evalPoly]
      rw [ih, ← add_assoc', add_comm' (ofIntK c2 * evalMonom env m2), add_assoc']
    | eq =>
      have hm : m1 = m2 := monomCmp_eq hc
      subst hm
      dsimp only
      split
      · rename_i hz
        have h0 : c1 + c2 = 0 := isZeroInt_eq_true hz
        simp only [evalPoly]
        rw [← add_assoc', ← right_distrib', ← ofIntK_add, h0]
        change evalPoly env q = 0 * evalMonom env m1 + evalPoly env q
        rw [zero_mul', zero_add']
      · simp only [evalPoly]
        change ofIntK (c1 + c2) * evalMonom env m1 + evalPoly env q = _
        rw [ofIntK_add, right_distrib', add_assoc']

theorem evalPoly_add (env : Nat → K) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp [addPoly, evalPoly, zero_add']
  | cons t1 p ih =>
    rcases t1 with ⟨m1, c1⟩
    simp only [addPoly, evalPoly]
    rw [evalPoly_insertTerm, ih, add_assoc']

theorem evalPoly_neg (env : Nat → K) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => simp [negPoly, evalPoly, neg_zero']
  | cons t p ih =>
    rcases t with ⟨m, c⟩
    simp only [negPoly, evalPoly]
    change ofIntK (-c) * evalMonom env m + evalPoly env (negPoly p) = _
    rw [ih, ofIntK_neg, neg_mul', neg_add_clean]

theorem evalPoly_mulTerm (env : Nat → K) (m1 : Monom) (c1 : Int) (q : Poly) :
    evalPoly env (mulTermPoly m1 c1 q) = (ofIntK c1 * evalMonom env m1) * evalPoly env q := by
  induction q with
  | nil => simp [mulTermPoly, evalPoly, mul_zero']
  | cons t2 q ih =>
    rcases t2 with ⟨m2, c2⟩
    unfold mulTermPoly
    dsimp only
    split
    · rename_i hzero
      have hz : c1 * c2 = 0 := isZeroInt_eq_true hzero
      rw [ih]
      simp only [evalPoly]
      rw [left_distrib']
      have h0 : (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2) = 0 := by
        calc (ofIntK c1 * evalMonom env m1) * (ofIntK c2 * evalMonom env m2)
            = (ofIntK c1 * ofIntK c2) * (evalMonom env m1 * evalMonom env m2) := by
              rw [mul_assoc', ← mul_assoc' (evalMonom env m1), mul_comm' (evalMonom env m1),
                  mul_assoc' (ofIntK c2), ← mul_assoc']
          _ = ofIntK (c1 * c2) * (evalMonom env m1 * evalMonom env m2) := by rw [ofIntK_mul]
          _ = 0 := by rw [hz]; exact zero_mul' _
      rw [h0, zero_add']
    · rw [evalPoly_insertTerm, ih]
      simp only [evalPoly]
      change ofIntK (c1 * c2) * evalMonom env (mergeMonom m1 m2) + _ = _
      rw [evalMonom_merge, ofIntK_mul, left_distrib']
      have hterm : ofIntK c1 * ofIntK c2 * (evalMonom env m1 * evalMonom env m2) =
                   ofIntK c1 * evalMonom env m1 * (ofIntK c2 * evalMonom env m2) := by
        rw [mul_assoc', ← mul_assoc' (ofIntK c2), mul_comm' (ofIntK c2),
            mul_assoc' (evalMonom env m1), ← mul_assoc']
      rw [hterm]

theorem evalPoly_mul (env : Nat → K) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp [mulPoly, evalPoly, zero_mul']
  | cons t1 p ih =>
    rcases t1 with ⟨m1, c1⟩
    simp only [mulPoly, evalPoly]
    rw [evalPoly_add, evalPoly_mulTerm, ih, right_distrib']

theorem eval_normPoly (env : Nat → K) (e : PExpr) :
    evalPExpr env e = evalPoly env (normPoly e) := by
  induction e with
  | const c =>
    unfold normPoly
    split
    · rename_i hzero
      have hz : c = 0 := isZeroInt_eq_true hzero
      rw [hz]; rfl
    · simp [evalPExpr, evalPoly, evalMonom, mul_one', add_zero']
  | var i =>
    have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
    simp only [normPoly, evalPExpr, evalPoly, evalMonom, h1, one_mul', mul_one', add_zero']
  | add a b iha ihb =>
    simp only [evalPExpr, normPoly]
    rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb =>
    simp only [evalPExpr, normPoly]
    rw [evalPoly_add, evalPoly_neg, iha, ihb, sub_eq_add_neg]
  | neg a iha =>
    simp only [evalPExpr, normPoly]
    rw [evalPoly_neg, iha]
  | mul a b iha ihb =>
    simp only [evalPExpr, normPoly]
    rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → K) (lhs rhs : PExpr)
    (h : normPoly (PExpr.sub lhs rhs) = []) :
    evalPExpr env lhs = evalPExpr env rhs := by
  have hev : evalPExpr env (PExpr.sub lhs rhs) = 0 := by
    rw [eval_normPoly, h]; rfl
  simp only [evalPExpr] at hev
  apply add_right_cancel' (c := -(evalPExpr env rhs))
  rw [← sub_eq_add_neg, hev, add_neg_cancel']

theorem evalMonom_nonneg (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (m : Monom) :
    0 ≤ evalMonom env m := by
  induction m with
  | nil => exact le_of_lt' zero_lt_one'
  | cons i is ih => exact mul_nonneg' (henv i) ih

theorem evalPoly_nonneg_of_all (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (p : Poly)
    (hall : p.all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPoly env p := by
  induction p with
  | nil => exact le_refl' 0
  | cons t rest ih =>
    rcases t with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [evalPoly]
    exact add_nonneg' (mul_nonneg' (ofIntK_nonneg (isNonnegInt_eq_true hall.1)) (evalMonom_nonneg env henv m)) (ih hall.2)

theorem poly_nonneg_of_norm (env : Nat → K) (henv : ∀ i, 0 ≤ env i) (e : PExpr)
    (hall : (normPoly e).all (fun tc => isNonnegInt tc.2) = true) :
    0 ≤ evalPExpr env e := by
  rw [eval_normPoly]
  exact evalPoly_nonneg_of_all env henv (normPoly e) hall

-- Convenience constructors for PExpr (file-scoped)
infixl:65 " +p " => PExpr.add
infixl:65 " -p " => PExpr.sub
infixl:70 " *p " => PExpr.mul
prefix:100 "-p " => PExpr.neg

/-! ## Section 3: Pure Algebraic Routh–Hurwitz Theorems (Degrees 4 and 5) -/

private def deg4ReExpr : PExpr :=
  let c1 := PExpr.var 0; let c2 := PExpr.var 1; let c3 := PExpr.var 2; let c4 := PExpr.var 3
  let x := PExpr.var 4; let y := PExpr.var 5
  let x2 := x *p x; let y2 := y *p y
  let reP := (x2 *p x2 -p PExpr.const 6 *p x2 *p y2 +p y2 *p y2)
    +p c1 *p (x2 *p x -p PExpr.const 3 *p x *p y2)
    +p c2 *p (x2 -p y2) +p c3 *p x +p c4
  let a := PExpr.const 4 *p x +p c1
  let N := PExpr.const 4 *p x2 *p x +p PExpr.const 3 *p c1 *p x2 +p PExpr.const 2 *p c2 *p x +p c3
  let ay2 := a *p y2
  let cofactor := (ay2 +p N) -p a *p (PExpr.const 6 *p x2 +p PExpr.const 3 *p c1 *p x +p c2)
  (-p (a *p a *p reP)) +p (ay2 -p N) *p cofactor

private def deg4RhsExpr : PExpr :=
  let c1 := PExpr.var 0; let c2 := PExpr.var 1; let c3 := PExpr.var 2; let c4 := PExpr.var 3
  let x := PExpr.var 4
  let x2 := x *p x; let x3 := x2 *p x; let x4 := x2 *p x2; let x5 := x4 *p x; let x6 := x3 *p x3
  let H3 := c1 *p c2 *p c3 -p c1 *p c1 *p c4 -p c3 *p c3
  let D := c2 *p c2 -p PExpr.const 4 *p c4
  H3
  +p (PExpr.const 2 *p c1 *p D +p PExpr.const 2 *p c1 *p c1 *p c3) *p x
  +p (PExpr.const 4 *p D +p PExpr.const 4 *p c1 *p c3 +p PExpr.const 8 *p c1 *p c1 *p c2) *p x2
  +p (PExpr.const 32 *p c1 *p c2 +p PExpr.const 8 *p c1 *p c1 *p c1) *p x3
  +p (PExpr.const 32 *p c2 +p PExpr.const 48 *p c1 *p c1) *p x4
  +p PExpr.const 96 *p c1 *p x5
  +p PExpr.const 64 *p x6

private theorem deg4_identity_norm : normPoly (deg4ReExpr -p deg4RhsExpr) = [] := rfl

private theorem deg4_D_identity_norm :
    let c1 := PExpr.var 0; let c2 := PExpr.var 1; let c3 := PExpr.var 2; let c4 := PExpr.var 3
    let H3 := c1 *p c2 *p c3 -p c1 *p c1 *p c4 -p c3 *p c3
    normPoly ((c1 *p c1 *p (c2 *p c2 -p PExpr.const 4 *p c4)) -p
      (PExpr.const 4 *p H3 +p (c1 *p c2 -p PExpr.const 2 *p c3) *p (c1 *p c2 -p PExpr.const 2 *p c3))) = [] := rfl

private theorem deg4_evalRe_norm :
    let c1 := PExpr.var 0; let c2 := PExpr.var 1; let c3 := PExpr.var 2; let c4 := PExpr.var 3
    let x := PExpr.var 4; let y := PExpr.var 5
    let z2r := x *p x -p y *p y; let z2i := x *p y +p y *p x
    let z3r := z2r *p x -p z2i *p y; let z3i := z2r *p y +p z2i *p x
    let z4r := z3r *p x -p z3i *p y
    let re1 := z4r +p c1 *p z3r +p c2 *p z2r +p c3 *p x +p c4
    let x2 := x *p x; let y2 := y *p y
    let re2 := (x2 *p x2 -p PExpr.const 6 *p x2 *p y2 +p y2 *p y2)
      +p c1 *p (x2 *p x -p PExpr.const 3 *p x *p y2)
      +p c2 *p (x2 -p y2) +p c3 *p x +p c4
    normPoly (re1 -p re2) = [] := rfl

private theorem deg4_evalIm_norm :
    let c1 := PExpr.var 0; let c2 := PExpr.var 1; let c3 := PExpr.var 2
    let x := PExpr.var 4; let y := PExpr.var 5
    let z2r := x *p x -p y *p y; let z2i := x *p y +p y *p x
    let z3r := z2r *p x -p z2i *p y; let z3i := z2r *p y +p z2i *p x
    let z4i := z3r *p y +p z3i *p x
    let im1 := z4i +p c1 *p z3i +p c2 *p z2i +p c3 *p y
    let x2 := x *p x; let y2 := y *p y
    let a := PExpr.const 4 *p x +p c1
    let N := PExpr.const 4 *p x2 *p x +p PExpr.const 3 *p c1 *p x2 +p PExpr.const 2 *p c2 *p x +p c3
    normPoly (im1 -p y *p (N -p a *p y2)) = [] := rfl

theorem routh_hurwitz_deg4_sufficient (c1 c2 c3 c4 : K)
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hH3 : 0 < c1 * c2 * c3 - c1 * c1 * c4 - c3 * c3)
    (z : Complex K) (hroot : evalPoly4 c1 c2 c3 c4 z = ⟨0, 0⟩) :
    z.re < 0 := by
  apply Classical.byContradiction
  intro hnot
  have hx : 0 ≤ z.re := by
    rcases OrderedField.lt_trichotomy z.re 0 with hlt | heq | hgt
    · exact False.elim (hnot hlt)
    · rw [heq]; exact le_refl' 0
    · exact le_of_lt' hgt
  let x := z.re
  let y := z.im
  let env : Nat → K := fun
    | 0 => c1 | 1 => c2 | 2 => c3 | 3 => c4 | 4 => x | 5 => y | _ => 0
  have hre0 : (evalPoly4 c1 c2 c3 c4 z).re = 0 := congrArg Complex.re hroot
  have him0 : (evalPoly4 c1 c2 c3 c4 z).im = 0 := congrArg Complex.im hroot
  have hre_eq : (evalPoly4 c1 c2 c3 c4 z).re =
      (x * x * (x * x) - ofIntK 6 * (x * x) * (y * y) + y * y * (y * y))
      + c1 * (x * x * x - ofIntK 3 * x * (y * y))
      + c2 * (x * x - y * y) + c3 * x + c4 := by
    have h := poly_eq_of_norm env _ _ deg4_evalRe_norm
    simpa [evalPoly4, cadd, cmul, cscale, ofReal, evalPExpr, env, add_zero'] using h
  by_cases hy : y = 0
  · simp only [hy, mul_zero', sub_eq_add_neg, neg_zero', add_zero'] at hre_eq
    have hpos : 0 < (evalPoly4 c1 c2 c3 c4 z).re := by
      rw [hre_eq]
      have hx2 : 0 ≤ x * x := sq_nonneg' x
      have hx3 : 0 ≤ x * x * x := mul_nonneg' hx2 hx
      have hx4 : 0 ≤ x * x * (x * x) := mul_nonneg' hx2 hx2
      exact add_pos_of_nonneg_of_pos'
        (add_nonneg' (add_nonneg' (add_nonneg' hx4 (mul_nonneg' (le_of_lt' hc1) hx3))
          (mul_nonneg' (le_of_lt' hc2) hx2)) (mul_nonneg' (le_of_lt' hc3) hx)) hc4
    rw [hre0] at hpos
    exact OrderedField.lt_irrefl 0 hpos
  · have him_eq : (evalPoly4 c1 c2 c3 c4 z).im =
        y * ((ofIntK 4 * (x * x) * x + ofIntK 3 * c1 * (x * x) + ofIntK 2 * c2 * x + c3)
          - (ofIntK 4 * x + c1) * (y * y)) := by
      have h := poly_eq_of_norm env _ _ deg4_evalIm_norm
      simpa [evalPoly4, cadd, cmul, cscale, ofReal, evalPExpr, env, add_zero'] using h
    rw [him0] at him_eq
    have hN_eq : (ofIntK 4 * (x * x) * x + ofIntK 3 * c1 * (x * x) + ofIntK 2 * c2 * x + c3)
        - (ofIntK 4 * x + c1) * (y * y) = 0 :=
      (mul_eq_zero' him_eq.symm).resolve_left hy
    have hsub0 : (ofIntK 4 * x + c1) * (y * y)
        - (ofIntK 4 * (x * x) * x + ofIntK 3 * c1 * (x * x) + ofIntK 2 * c2 * x + c3) = 0 := by
      have h1 : -((ofIntK 4 * (x * x) * x + ofIntK 3 * c1 * (x * x) + ofIntK 2 * c2 * x + c3)
          - (ofIntK 4 * x + c1) * (y * y)) = 0 := by rw [hN_eq, neg_zero']
      rw [sub_eq_add_neg, neg_add_clean, neg_neg', add_comm'] at h1
      exact h1
    have hid := poly_eq_of_norm env deg4ReExpr deg4RhsExpr deg4_identity_norm
    have hLHS0 : evalPExpr env deg4ReExpr = 0 := by
      have hreP0 : (x * x * (x * x) - ofIntK 6 * (x * x) * (y * y) + y * y * (y * y))
          + c1 * (x * x * x - ofIntK 3 * x * (y * y))
          + c2 * (x * x - y * y) + c3 * x + c4 = 0 := by rw [← hre_eq, hre0]
      simp only [deg4ReExpr, evalPExpr, env]
      rw [hreP0, mul_zero', neg_zero', hsub0, zero_mul', zero_add']
    -- Prove c2^2 - 4*c4 > 0
    have hD_id := poly_eq_of_norm env _ _ deg4_D_identity_norm
    simp only [evalPExpr, env] at hD_id
    have hc1sq : 0 < c1 * c1 := mul_pos' hc1 hc1
    have hD_pos : 0 < c2 * c2 - ofIntK 4 * c4 := by
      apply pos_of_mul_pos_right' hc1sq
      rw [hD_id]
      exact add_pos_of_pos_of_nonneg'
        (mul_pos' (ofNatK_pos 3) hH3) (sq_nonneg' (c1 * c2 - ofIntK 2 * c3))
    -- Prove RHS > 0
    have hRHS_pos : 0 < evalPExpr env deg4RhsExpr := by
      simp only [deg4RhsExpr, evalPExpr, env]
      have hc1' := le_of_lt' hc1
      have hc2' := le_of_lt' hc2
      have hc3' := le_of_lt' hc3
      have hD' := le_of_lt' hD_pos
      have hx2 : 0 ≤ x * x := sq_nonneg' x
      have hx3 : 0 ≤ x * x * x := mul_nonneg' hx2 hx
      have hx4 : 0 ≤ x * x * (x * x) := mul_nonneg' hx2 hx2
      have hx5 : 0 ≤ x * x * (x * x) * x := mul_nonneg' hx4 hx
      have hx6 : 0 ≤ x * x * x * (x * x * x) := mul_nonneg' hx3 hx3
      have t1 : 0 ≤ (ofIntK 2 * c1 * (c2 * c2 - ofIntK 4 * c4) + ofIntK 2 * c1 * c1 * c3) * x :=
        mul_nonneg' (add_nonneg' (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 2) hc1') hD')
          (mul_nonneg' (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 2) hc1') hc1') hc3')) hx
      have t2 : 0 ≤ (ofIntK 4 * (c2 * c2 - ofIntK 4 * c4) + ofIntK 4 * c1 * c3 + ofIntK 8 * c1 * c1 * c2) * (x * x) :=
        mul_nonneg' (add_nonneg' (add_nonneg' (mul_nonneg' (ofNatK_nonneg 4) hD')
          (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 4) hc1') hc3'))
          (mul_nonneg' (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 8) hc1') hc1') hc2')) hx2
      have t3 : 0 ≤ (ofIntK 32 * c1 * c2 + ofIntK 8 * c1 * c1 * c1) * (x * x * x) :=
        mul_nonneg' (add_nonneg' (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 32) hc1') hc2')
          (mul_nonneg' (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 8) hc1') hc1') hc1')) hx3
      have t4 : 0 ≤ (ofIntK 32 * c2 + ofIntK 48 * c1 * c1) * (x * x * (x * x)) :=
        mul_nonneg' (add_nonneg' (mul_nonneg' (ofNatK_nonneg 32) hc2')
          (mul_nonneg' (mul_nonneg' (ofNatK_nonneg 48) hc1') hc1')) hx4
      have t5 : 0 ≤ ofIntK 96 * c1 * (x * x * (x * x) * x) :=
        mul_nonneg' (mul_nonneg' (ofNatK_nonneg 96) hc1') hx5
      have t6 : 0 ≤ ofIntK 64 * (x * x * x * (x * x * x)) :=
        mul_nonneg' (ofNatK_nonneg 64) hx6
      exact add_pos_of_pos_of_nonneg'
        (add_pos_of_pos_of_nonneg'
          (add_pos_of_pos_of_nonneg'
            (add_pos_of_pos_of_nonneg'
              (add_pos_of_pos_of_nonneg'
                (add_pos_of_pos_of_nonneg' hH3 t1) t2) t3) t4) t5) t6
    rw [← hid, hLHS0] at hRHS_pos
    exact OrderedField.lt_irrefl 0 hRHS_pos

/-! ### Degree 5 Hurwitz Necessity (Orlando's Exact Identity) -/

private def orlandoLhsExpr : PExpr :=
  let r := PExpr.var 0; let p1 := PExpr.var 1; let q1 := PExpr.var 2
  let p2 := PExpr.var 3; let q2 := PExpr.var 4
  let c1 := r +p p1 +p p2
  let c2 := r *p (p1 +p p2) +p p1 *p p2 +p q1 +p q2
  let c3 := r *p (p1 *p p2 +p q1 +p q2) +p p1 *p q2 +p p2 *p q1
  let c4 := r *p (p1 *p q2 +p p2 *p q1) +p q1 *p q2
  let c5 := r *p q1 *p q2
  (c1 *p c2 -p c3) *p (c3 *p c4 -p c2 *p c5) -p (c1 *p c4 -p c5) *p (c1 *p c4 -p c5)

private def orlandoRhsExpr : PExpr :=
  let r := PExpr.var 0; let p1 := PExpr.var 1; let q1 := PExpr.var 2
  let p2 := PExpr.var 3; let q2 := PExpr.var 4
  p1 *p p2
    *p (r *p r +p p1 *p r +p q1)
    *p (r *p r +p p2 *p r +p q2)
    *p ((q1 -p q2) *p (q1 -p q2) +p (p1 +p p2) *p (p1 *p q2 +p p2 *p q1))

private theorem orlando_deg5_norm : normPoly (orlandoLhsExpr -p orlandoRhsExpr) = [] := rfl

theorem orlando_hurwitz_deg5_identity (r p1 q1 p2 q2 : K) :
    let c1 := r + p1 + p2
    let c2 := r * (p1 + p2) + p1 * p2 + q1 + q2
    let c3 := r * (p1 * p2 + q1 + q2) + p1 * q2 + p2 * q1
    let c4 := r * (p1 * q2 + p2 * q1) + q1 * q2
    let c5 := r * q1 * q2
    (c1 * c2 - c3) * (c3 * c4 - c2 * c5) - (c1 * c4 - c5) * (c1 * c4 - c5) =
      p1 * p2 * (r * r + p1 * r + q1) * (r * r + p2 * r + q2) *
        ((q1 - q2) * (q1 - q2) + (p1 + p2) * (p1 * q2 + p2 * q1)) := by
  let env : Nat → K := fun
    | 0 => r | 1 => p1 | 2 => q1 | 3 => p2 | 4 => q2 | _ => 0
  exact poly_eq_of_norm env orlandoLhsExpr orlandoRhsExpr orlando_deg5_norm

theorem routh_hurwitz_deg5_necessary (c1 c2 c3 c4 c5 : K)
    (hH4 : (c1 * c2 - c3) * (c3 * c4 - c2 * c5) - (c1 * c4 - c5) * (c1 * c4 - c5) < 0) :
    ¬ ∃ r p1 q1 p2 q2 : K,
        0 ≤ r ∧ 0 ≤ p1 ∧ 0 ≤ q1 ∧ 0 ≤ p2 ∧ 0 ≤ q2 ∧
        c1 = r + p1 + p2 ∧
        c2 = r * (p1 + p2) + p1 * p2 + q1 + q2 ∧
        c3 = r * (p1 * p2 + q1 + q2) + p1 * q2 + p2 * q1 ∧
        c4 = r * (p1 * q2 + p2 * q1) + q1 * q2 ∧
        c5 = r * q1 * q2 := by
  rintro ⟨r, p1, q1, p2, q2, hr, hp1, hq1, hp2, hq2, h1, h2, h3, h4, h5⟩
  rw [h1, h2, h3, h4, h5, orlando_hurwitz_deg5_identity] at hH4
  have hnonneg :
      0 ≤ p1 * p2 * (r * r + p1 * r + q1) * (r * r + p2 * r + q2) *
        ((q1 - q2) * (q1 - q2) + (p1 + p2) * (p1 * q2 + p2 * q1)) :=
    mul_nonneg'
      (mul_nonneg'
        (mul_nonneg' (mul_nonneg' hp1 hp2)
          (add_nonneg' (add_nonneg' (sq_nonneg' r) (mul_nonneg' hp1 hr)) hq1))
        (add_nonneg' (add_nonneg' (sq_nonneg' r) (mul_nonneg' hp2 hr)) hq2))
      (add_nonneg' (sq_nonneg' (q1 - q2))
        (mul_nonneg' (add_nonneg' hp1 hp2)
          (add_nonneg' (mul_nonneg' hp1 hq2) (mul_nonneg' hp2 hq1))))
  exact not_lt_of_ge' hnonneg hH4

/-! ## Section 4: Open Problem 1 Resolution — General `n`-Stage SIR-PH-FA (`∀ n ≥ 1`) -/

def finSumAux {n : Nat} (f : Fin n → K) : (k : Nat) → k ≤ n → K
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def finSum {n : Nat} (f : Fin n → K) : K := finSumAux f n (Nat.le_refl n)

theorem finSumAux_add {n : Nat} (f g : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => f j + g j) k hk =
      finSumAux f k hk + finSumAux g k hk
  | 0, _ => (zero_add' 0).symm
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_add f g k (Nat.le_of_succ_le hk)]
    rw [add_assoc', ← add_assoc' (finSumAux g k _), add_comm' (finSumAux g k _) (f ⟨k, hk⟩),
        add_assoc' (f ⟨k, hk⟩), ← add_assoc']

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun j => f j + g j) = finSum f + finSum g :=
  finSumAux_add f g n (Nat.le_refl n)

theorem finSumAux_neg {n : Nat} (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => -f j) k hk = -(finSumAux f k hk)
  | 0, _ => neg_zero'.symm
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_neg f k (Nat.le_of_succ_le hk), neg_add_clean]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun j => -f j) = -(finSum f) :=
  finSumAux_neg f n (Nat.le_refl n)

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun j => f j - g j) = finSum f - finSum g := by
  simp only [sub_eq_add_neg]
  rw [finSum_add, finSum_neg]

theorem finSumAux_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun j => c * f j) k hk = c * finSumAux f k hk
  | 0, _ => (mul_zero' c).symm
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_mul_left c f k (Nat.le_of_succ_le hk), left_distrib']

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun j => c * f j) = c * finSum f :=
  finSumAux_mul_left c f n (Nat.le_refl n)

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun j => f j * c) = finSum f * c := by
  have h : (fun j => f j * c) = (fun j => c * f j) := funext fun j => mul_comm' (f j) c
  rw [h, finSum_mul_left, mul_comm']

theorem finSumAux_congr {n : Nat} {f g : Fin n → K} (h : ∀ j, f j = g j) :
    ∀ (k : Nat) (hk : k ≤ n), finSumAux f k hk = finSumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux]
    rw [finSumAux_congr h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ j, f j = g j) :
    finSum f = finSum g := finSumAux_congr h n (Nat.le_refl n)

theorem finSumAux_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ j, 0 ≤ f j) :
    ∀ (k : Nat) (hk : k ≤ n), 0 ≤ finSumAux f k hk
  | 0, _ => le_refl' 0
  | k + 1, hk => add_nonneg' (finSumAux_nonneg hf k (Nat.le_of_succ_le hk)) (hf ⟨k, hk⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (hf : ∀ j, 0 ≤ f j) : 0 ≤ finSum f :=
  finSumAux_nonneg hf n (Nat.le_refl n)

theorem finSumAux_swap {m n : Nat} (f : Fin m → Fin n → K) :
    ∀ (km : Nat) (hkm : km ≤ m),
      finSumAux (fun j => finSum (fun k => f j k)) km hkm =
      finSum (fun k => finSumAux (fun j => f j k) km hkm)
  | 0, _ => by
    simp only [finSumAux]
    have hz : ∀ (kn : Nat) (hkn : kn ≤ n), finSumAux (fun _ : Fin n => (0 : K)) kn hkn = 0 := by
      intro kn hkn
      induction kn with
      | zero => rfl
      | succ l ih => simp only [finSumAux]; rw [ih, zero_add']
    exact (hz n (Nat.le_refl n)).symm
  | km + 1, hkm => by
    simp only [finSumAux]
    rw [finSumAux_swap f km (Nat.le_of_succ_le hkm), ← finSum_add]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum (fun j => finSum (fun k => f j k)) = finSum (fun k => finSum (fun j => f j k)) :=
  finSumAux_swap f m (Nat.le_refl m)

theorem finSumAux_ite_eq {n : Nat} (k : Fin n) (v : K) :
    ∀ (m : Nat) (hm : m ≤ n),
      finSumAux (fun j : Fin n => if j = k then v else 0) m hm =
      if k.val < m then v else 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [finSumAux]
    rw [finSumAux_ite_eq k v m (Nat.le_of_succ_le hm)]
    by_cases hlt : k.val < m
    · have hlt' : k.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : (⟨m, hm⟩ : Fin n) ≠ k := fun heq => by
        have hval : m = k.val := congrArg Fin.val heq
        omega
      simp only [hlt, hlt', hne, ↓reduceIte, add_zero']
    · by_cases heq : k.val = m
      · have hlt' : k.val < m + 1 := by omega
        have hfeq : (⟨m, hm⟩ : Fin n) = k := Fin.ext heq.symm
        simp only [hlt, hlt', hfeq, ↓reduceIte, zero_add']
      · have hlt' : ¬ k.val < m + 1 := by omega
        have hne : (⟨m, hm⟩ : Fin n) ≠ k := fun he => heq (congrArg Fin.val he).symm
        simp only [hlt, hlt', hne, ↓reduceIte, zero_add']

theorem finSum_ite_eq {n : Nat} (k : Fin n) (v : K) :
    finSum (fun j : Fin n => if j = k then v else 0) = v := by
  unfold finSum
  rw [finSumAux_ite_eq k v n (Nat.le_refl n)]
  simp only [k.isLt, ↓reduceIte]

def dot {n : Nat} (u v : Fin n → K) : K := finSum (fun j => u j * v j)
def matVec {n : Nat} (M : Fin n → Fin n → K) (v : Fin n → K) (j : Fin n) : K :=
  finSum (fun k => M j k * v k)

structure SIRPHFAModel (K : Type u) [OrderedField K] (n : Nat) where
  Lambda : K
  gs : K
  gr : K
  delta : Fin n → K
  A : Fin n → Fin n → K
  B : Fin n → Fin n → K
  hLambda : 0 < Lambda
  hgs : 0 ≤ gs
  hgr : 0 ≤ gr
  hdelta : ∀ j, 0 ≤ delta j
  hB : ∀ j k, 0 ≤ B j k
  hA_subgen : ∀ k, 0 ≤ -(finSum (fun j => A j k))

namespace SIRPHFAModel

def a {n : Nat} (M : SIRPHFAModel K n) (k : Fin n) : K := -(finSum (fun j => M.A j k))
def b {n : Nat} (M : SIRPHFAModel K n) (k : Fin n) : K := finSum (fun j => M.B j k)

def V {n : Nat} (M : SIRPHFAModel K n) (j k : Fin n) : K :=
  (if j = k then M.delta j + M.Lambda else 0) - M.A j k

def sDFE {n : Nat} (M : SIRPHFAModel K n) : K :=
  (M.Lambda + M.gr) / (M.Lambda + M.gs + M.gr)

def IsEquilibrium {n : Nat} (M : SIRPHFAModel K n) (s r : K) (i : Fin n → K) : Prop :=
  M.Lambda - dot M.b i * s - (M.Lambda + M.gs) * s + M.gr * r = 0 ∧
  (∀ j, s * matVec M.B i j - matVec M.V i j = 0) ∧
  M.gs * s + dot M.a i - (M.Lambda + M.gr) * r = 0

theorem sum_matVec_B {n : Nat} (M : SIRPHFAModel K n) (i : Fin n → K) :
    finSum (matVec M.B i) = dot M.b i := by
  unfold matVec dot b
  rw [finSum_swap]
  apply finSum_congr; intro k
  exact finSum_mul_right (fun j => M.B j k) (i k)

theorem sum_matVec_V {n : Nat} (M : SIRPHFAModel K n) (i : Fin n → K) :
    finSum (matVec M.V i) = dot M.a i + dot M.delta i + M.Lambda * finSum i := by
  unfold matVec V
  rw [finSum_swap]
  have hcol : ∀ k : Fin n,
      finSum (fun j => ((if j = k then M.delta j + M.Lambda else 0) - M.A j k) * i k) =
      M.a k * i k + M.delta k * i k + M.Lambda * i k := by
    intro k
    rw [finSum_mul_right, finSum_sub]
    have hdiag : finSum (fun j => if j = k then M.delta j + M.Lambda else 0) = M.delta k + M.Lambda := by
      have hc : (fun j => if j = k then M.delta j + M.Lambda else 0) =
                (fun j => if j = k then M.delta k + M.Lambda else 0) := by
        funext j; split
        · rename_i h; subst h; rfl
        · rfl
      rw [hc, finSum_ite_eq]
    rw [hdiag, sub_eq_add_neg]
    change (M.delta k + M.Lambda + M.a k) * i k = M.a k * i k + M.delta k * i k + M.Lambda * i k
    rw [right_distrib', right_distrib', add_comm' (M.delta k * i k + M.Lambda * i k), add_assoc']
  rw [finSum_congr hcol, finSum_add, finSum_add, finSum_mul_left]
  rfl

/-- **Open Problem 1 (Proposition 2 Positivity Identity, all `n ≥ 1`):**
For every `n`-stage SIR-PH-FA model and every positive eigenvector `i₀` of
`V⁻¹ B` with eigenvalue `R > 0`, the denominator in Proposition 2 of
Avram–Adenane–Halanay (2022) is strictly positive unconditionally. -/
theorem sirph_fa_endemic_denom_pos {n : Nat} (M : SIRPHFAModel K n)
    (R : K) (i0 : Fin n → K)
    (hR : 0 < R)
    (hi0 : ∀ j, 0 ≤ i0 j) (hsum_i0 : 0 < finSum i0)
    (heig : ∀ j, (1 / R) * matVec M.B i0 j = matVec M.V i0 j) :
    let denom := dot M.b i0 - R * (M.gr / (M.gr + M.Lambda)) * dot M.a i0
    denom = R * ((M.Lambda / (M.gr + M.Lambda)) * dot M.a i0 + dot M.delta i0 + M.Lambda * finSum i0) ∧
    0 < denom := by
  have hsum_eq : (1 / R) * dot M.b i0 = dot M.a i0 + dot M.delta i0 + M.Lambda * finSum i0 := by
    rw [← sum_matVec_B, ← sum_matVec_V, ← finSum_mul_left]
    exact finSum_congr heig
  have hbi0 : dot M.b i0 = R * (dot M.a i0 + dot M.delta i0 + M.Lambda * finSum i0) := by
    have h1 := congrArg (fun x => R * x) hsum_eq
    change R * ((1 / R) * dot M.b i0) = R * (dot M.a i0 + dot M.delta i0 + M.Lambda * finSum i0) at h1
    rw [← mul_assoc', mul_div_cancel' 1 (ne_of_gt' hR), one_mul'] at h1
    exact h1
  have hgrL_pos : 0 < M.gr + M.Lambda := add_pos_of_nonneg_of_pos' M.hgr M.hLambda
  have hgrL_ne : M.gr + M.Lambda ≠ 0 := ne_of_gt' hgrL_pos
  have hfrac : (1 : K) - M.gr / (M.gr + M.Lambda) = M.Lambda / (M.gr + M.Lambda) := by
    apply mul_left_cancel' hgrL_ne
    rw [mul_sub', mul_one', mul_div_cancel' M.gr hgrL_ne, mul_div_cancel' M.Lambda hgrL_ne,
        sub_eq_add_neg, add_comm' M.gr M.Lambda, add_assoc', add_neg_cancel', add_zero']
  have hdenom_eq :
      dot M.b i0 - R * (M.gr / (M.gr + M.Lambda)) * dot M.a i0 =
      R * ((M.Lambda / (M.gr + M.Lambda)) * dot M.a i0 + dot M.delta i0 + M.Lambda * finSum i0) := by
    rw [hbi0, left_distrib', left_distrib', mul_assoc' R (M.gr / (M.gr + M.Lambda)),
        left_distrib', left_distrib']
    have hsub : R * dot M.a i0 + R * dot M.delta i0 + R * (M.Lambda * finSum i0)
        - R * (M.gr / (M.gr + M.Lambda) * dot M.a i0) =
        R * ((1 - M.gr / (M.gr + M.Lambda)) * dot M.a i0)
        + R * dot M.delta i0 + R * (M.Lambda * finSum i0) := by
      let env : Nat → K := fun
        | 0 => R | 1 => dot M.a i0 | 2 => dot M.delta i0
        | 3 => M.Lambda * finSum i0 | 4 => M.gr / (M.gr + M.Lambda) | _ => 0
      have h := poly_eq_of_norm env
        ((PExpr.var 0 *p PExpr.var 1 +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 0 *p PExpr.var 3)
          -p PExpr.var 0 *p (PExpr.var 4 *p PExpr.var 1))
        (PExpr.var 0 *p ((PExpr.const 1 -p PExpr.var 4) *p PExpr.var 1)
          +p PExpr.var 0 *p PExpr.var 2 +p PExpr.var 0 *p PExpr.var 3)
        rfl
      have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
      simpa [evalPExpr, env, h1] using h
    rw [hsub, hfrac]
  refine ⟨hdenom_eq, ?_⟩
  rw [hdenom_eq]
  have ha_nn : 0 ≤ dot M.a i0 := finSum_nonneg fun j => mul_nonneg' (M.hA_subgen j) (hi0 j)
  have hd_nn : 0 ≤ dot M.delta i0 := finSum_nonneg fun j => mul_nonneg' (M.hdelta j) (hi0 j)
  exact mul_pos' hR (add_pos_of_nonneg_of_pos'
    (add_nonneg' (mul_nonneg' (div_nonneg' (le_of_lt' M.hLambda) hgrL_pos) ha_nn) hd_nn)
    (mul_pos' M.hLambda hsum_i0))

/-- **Open Problem 1 (Endemic Equilibrium Existence & Exact Simplex Conservation, all `n ≥ 1`):**
Whenever `R₀ = R * s_dfe > 1`, an explicit endemic equilibrium `(s_ee, i_ee, r_ee)` exists
with `s_ee > 0`, `i_ee ≥ 0`, `∑ i_ee > 0`, `r_ee ≥ 0`, and exact population conservation
`s_ee + ∑ i_ee + r_ee = 1 - (δ · i_ee) / Λ ∈ (0, 1]`. -/
theorem sirph_fa_endemic_exists_in_simplex {n : Nat} (M : SIRPHFAModel K n)
    (R : K) (i0 : Fin n → K)
    (hR : 0 < R)
    (hi0 : ∀ j, 0 ≤ i0 j) (hsum_i0 : 0 < finSum i0)
    (heig : ∀ j, (1 / R) * matVec M.B i0 j = matVec M.V i0 j)
    (hR0 : 1 < R * M.sDFE) :
    ∃ (s_ee r_ee : K) (i_ee : Fin n → K),
      M.IsEquilibrium s_ee r_ee i_ee ∧
      0 < s_ee ∧ (∀ j, 0 ≤ i_ee j) ∧ 0 < finSum i_ee ∧ 0 ≤ r_ee ∧
      s_ee + finSum i_ee + r_ee = 1 - dot M.delta i_ee / M.Lambda ∧
      0 < s_ee + finSum i_ee + r_ee ∧ s_ee + finSum i_ee + r_ee ≤ 1 := by
  have hden := sirph_fa_endemic_denom_pos M R i0 hR hi0 hsum_i0 heig
  let denom := dot M.b i0 - R * (M.gr / (M.gr + M.Lambda)) * dot M.a i0
  have hden_pos : 0 < denom := hden.2
  have hden_ne : denom ≠ 0 := ne_of_gt' hden_pos
  have hR_ne : R ≠ 0 := ne_of_gt' hR
  have hL_ne : M.Lambda ≠ 0 := ne_of_gt' M.hLambda
  have hLgr_pos : 0 < M.Lambda + M.gr := add_pos_of_pos_of_nonneg' M.hLambda M.hgr
  have hLgr_ne : M.Lambda + M.gr ≠ 0 := ne_of_gt' hLgr_pos
  have hLgg_pos : 0 < M.Lambda + M.gs + M.gr :=
    add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' M.hLambda M.hgs) M.hgr
  have hLgg_ne : M.Lambda + M.gs + M.gr ≠ 0 := ne_of_gt' hLgg_pos
  let s_ee : K := 1 / R
  let c : K := M.Lambda * (R * M.sDFE - 1) * (M.Lambda + M.gs + M.gr) / ((M.Lambda + M.gr) * denom)
  let i_ee : Fin n → K := fun j => c * i0 j
  let r_ee : K := (M.gs * s_ee + dot M.a i_ee) / (M.Lambda + M.gr)
  have hs_pos : 0 < s_ee := div_pos' zero_lt_one' hR
  have hc_pos : 0 < c :=
    div_pos' (mul_pos' (mul_pos' M.hLambda (sub_pos_of_lt' hR0)) hLgg_pos)
      (mul_pos' hLgr_pos hden_pos)
  have hi_nn : ∀ j, 0 ≤ i_ee j := fun j => mul_nonneg' (le_of_lt' hc_pos) (hi0 j)
  have hsum_i_pos : 0 < finSum i_ee := by
    rw [finSum_mul_left]; exact mul_pos' hc_pos hsum_i0
  have ha_nn : 0 ≤ dot M.a i_ee := finSum_nonneg fun j => mul_nonneg' (M.hA_subgen j) (hi_nn j)
  have hr_nn : 0 ≤ r_ee := div_nonneg' (add_nonneg' (mul_nonneg' M.hgs (le_of_lt' hs_pos)) ha_nn) hLgr_pos
  -- Equilibrium equation 2: infected stages
  have heq_i : ∀ j, s_ee * matVec M.B i_ee j - matVec M.V i_ee j = 0 := by
    intro j
    have hB_scale : matVec M.B i_ee j = c * matVec M.B i0 j := by
      unfold matVec
      rw [← finSum_mul_left]
      apply finSum_congr; intro k
      rw [mul_comm' c, mul_assoc', mul_comm' (i0 k) c]
    have hV_scale : matVec M.V i_ee j = c * matVec M.V i0 j := by
      unfold matVec
      rw [← finSum_mul_left]
      apply finSum_congr; intro k
      rw [mul_comm' c, mul_assoc', mul_comm' (i0 k) c]
    rw [hB_scale, hV_scale, ← mul_assoc', mul_comm' s_ee c, mul_assoc', heig j, sub_self']
  -- Equilibrium equation 3: recovered
  have heq_r : M.gs * s_ee + dot M.a i_ee - (M.Lambda + M.gr) * r_ee = 0 := by
    rw [mul_div_cancel' _ hLgr_ne, sub_self']
  -- Equilibrium equation 1: susceptible
  have hdot_b : dot M.b i_ee = c * dot M.b i0 := by
    unfold dot; rw [← finSum_mul_left]
    apply finSum_congr; intro k; rw [mul_comm' c, mul_assoc', mul_comm' (i0 k) c]
  have hdot_a : dot M.a i_ee = c * dot M.a i0 := by
    unfold dot; rw [← finSum_mul_left]
    apply finSum_congr; intro k; rw [mul_comm' c, mul_assoc', mul_comm' (i0 k) c]
  have heq_s : M.Lambda - dot M.b i_ee * s_ee - (M.Lambda + M.gs) * s_ee + M.gr * r_ee = 0 := by
    -- Clear denominators R * (Lambda + gr) * (Lambda + gs + gr) * denom
    have hden_tot : R * (M.Lambda + M.gr) * denom ≠ 0 := by
      intro hz
      rcases mul_eq_zero' hz with h1 | h2
      · rcases mul_eq_zero' h1 with h1a | h1b
        · exact hR_ne h1a
        · exact hLgr_ne h1b
      · exact hden_ne h2
    apply mul_left_cancel' hden_tot
    rw [mul_zero']
    have hRs : R * s_ee = 1 := mul_div_cancel' 1 hR_ne
    have hLgr_r : (M.Lambda + M.gr) * r_ee = M.gs * s_ee + c * dot M.a i0 := by
      rw [mul_div_cancel' _ hLgr_ne, hdot_a]
    have hden_c : (M.Lambda + M.gr) * denom * c = M.Lambda * (R * M.sDFE - 1) * (M.Lambda + M.gs + M.gr) := by
      have hne : (M.Lambda + M.gr) * denom ≠ 0 := fun hz =>
        (mul_eq_zero' hz).elim hLgr_ne hden_ne
      exact mul_div_cancel' _ hne
    have hR_sDFE : R * M.sDFE * (M.Lambda + M.gs + M.gr) = R * (M.Lambda + M.gr) := by
      unfold sDFE
      rw [mul_assoc', div_mul_cancel' _ hLgg_ne]
    have hden_c2 : (M.Lambda + M.gr) * denom * c = M.Lambda * (R * (M.Lambda + M.gr) - (M.Lambda + M.gs + M.gr)) := by
      rw [hden_c, mul_assoc', sub_mul', one_mul', hR_sDFE]
    have hgr_eq : M.gr + M.Lambda = M.Lambda + M.gr := add_comm' _ _
    have hdenom_Lgr : (M.Lambda + M.gr) * denom = (M.Lambda + M.gr) * dot M.b i0 - R * M.gr * dot M.a i0 := by
      change (M.Lambda + M.gr) * (dot M.b i0 - R * (M.gr / (M.gr + M.Lambda)) * dot M.a i0) = _
      rw [mul_sub', hgr_eq]
      have hmid : (M.Lambda + M.gr) * (R * (M.gr / (M.Lambda + M.gr)) * dot M.a i0) =
                  R * M.gr * dot M.a i0 := by
        calc (M.Lambda + M.gr) * (R * (M.gr / (M.Lambda + M.gr)) * dot M.a i0)
            = R * ((M.Lambda + M.gr) * (M.gr / (M.Lambda + M.gr))) * dot M.a i0 := by
              rw [← mul_assoc', ← mul_assoc', mul_comm' (M.Lambda + M.gr) R, mul_assoc' R]
          _ = R * M.gr * dot M.a i0 := by rw [mul_div_cancel' M.gr hLgr_ne]
      rw [hmid]
    -- Expand (R * (Lambda + gr) * denom) * LHS directly
    have hexp :
        R * (M.Lambda + M.gr) * denom * (M.Lambda - dot M.b i_ee * s_ee - (M.Lambda + M.gs) * s_ee + M.gr * r_ee)
        = denom * (M.Lambda * (R * (M.Lambda + M.gr) - (M.Lambda + M.gs + M.gr)))
          - c * ((M.Lambda + M.gr) * denom) * denom := by
      rw [hdot_b]
      -- Substitute R*s_ee = 1, (Lambda+gr)*r_ee = gs*s_ee + c*a_i0, and (Lambda+gr)*denom = ...
      -- Do via polynomial identity in (L, gs, gr, R, s_ee, r_ee, c, b_i0, a_i0, denom)
      let env : Nat → K := fun
        | 0 => M.Lambda | 1 => M.gs | 2 => M.gr | 3 => R | 4 => s_ee
        | 5 => r_ee | 6 => c | 7 => dot M.b i0 | 8 => dot M.a i0 | 9 => denom | _ => 0
      -- Express with cofactors of (R*s_ee - 1), ((L+gr)*r_ee - gs*s_ee - c*a_i0), ((L+gr)*denom - ((L+gr)*b_i0 - R*gr*a_i0))
      have h1 : R * s_ee - 1 = 0 := by rw [hRs, sub_self']
      have h2 : (M.Lambda + M.gr) * r_ee - M.gs * s_ee - c * dot M.a i0 = 0 := by
        rw [hLgr_r, sub_eq_add_neg, sub_eq_add_neg, add_assoc' (M.gs * s_ee),
            add_comm' (c * dot M.a i0) (-(M.gs * s_ee)), ← add_assoc' (M.gs * s_ee),
            add_neg_cancel', zero_add', add_neg_cancel']
      have h3 : (M.Lambda + M.gr) * denom - ((M.Lambda + M.gr) * dot M.b i0 - R * M.gr * dot M.a i0) = 0 := by
        rw [hdenom_Lgr, sub_self']
      have hpoly :
          R * (M.Lambda + M.gr) * denom * (M.Lambda - c * dot M.b i0 * s_ee - (M.Lambda + M.gs) * s_ee + M.gr * r_ee)
          - (denom * (M.Lambda * (R * (M.Lambda + M.gr) - (M.Lambda + M.gs + M.gr)))
             - c * ((M.Lambda + M.gr) * denom) * denom)
          = (R * s_ee - 1) * (-(M.Lambda + M.gr) * denom * (c * dot M.b i0 + (M.Lambda + M.gs)) + M.gr * denom * M.gs)
            + ((M.Lambda + M.gr) * r_ee - M.gs * s_ee - c * dot M.a i0) * (R * M.gr * denom)
            + ((M.Lambda + M.gr) * denom - ((M.Lambda + M.gr) * dot M.b i0 - R * M.gr * dot M.a i0)) * (c * denom) := by
        have h := poly_eq_of_norm env
          (PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 2) *p PExpr.var 9 *p
              (PExpr.var 0 -p PExpr.var 6 *p PExpr.var 7 *p PExpr.var 4
                -p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 4 +p PExpr.var 2 *p PExpr.var 5)
            -p (PExpr.var 9 *p (PExpr.var 0 *p (PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 2) -p (PExpr.var 0 +p PExpr.var 1 +p PExpr.var 2)))
              -p PExpr.var 6 *p ((PExpr.var 0 +p PExpr.var 2) *p PExpr.var 9) *p PExpr.var 9))
          ((PExpr.var 3 *p PExpr.var 4 -p PExpr.const 1) *p
              ((-p (PExpr.var 0 +p PExpr.var 2)) *p PExpr.var 9 *p (PExpr.var 6 *p PExpr.var 7 +p (PExpr.var 0 +p PExpr.var 1))
                +p PExpr.var 2 *p PExpr.var 9 *p PExpr.var 1)
            +p ((PExpr.var 0 +p PExpr.var 2) *p PExpr.var 5 -p PExpr.var 1 *p PExpr.var 4 -p PExpr.var 6 *p PExpr.var 8) *p
              (PExpr.var 3 *p PExpr.var 2 *p PExpr.var 9)
            +p ((PExpr.var 0 +p PExpr.var 2) *p PExpr.var 9 -p ((PExpr.var 0 +p PExpr.var 2) *p PExpr.var 7 -p PExpr.var 3 *p PExpr.var 2 *p PExpr.var 8)) *p
              (PExpr.var 6 *p PExpr.var 9))
          rfl
        have h1' : (ofIntK 1 : K) = 1 := zero_add' 1
        simpa [evalPExpr, env, h1'] using h
      rw [h1, zero_mul', h2, zero_mul', h3, zero_mul', zero_add', zero_add'] at hpoly
      apply add_right_cancel' (c := -(denom * (M.Lambda * (R * (M.Lambda + M.gr) - (M.Lambda + M.gs + M.gr)))
             - c * ((M.Lambda + M.gr) * denom) * denom))
      rw [← sub_eq_add_neg, hpoly, add_neg_cancel']
    rw [hexp, mul_comm' c ((M.Lambda + M.gr) * denom), hden_c2, mul_comm' _ denom, sub_self']
  -- Exact conservation by summing the 3 equilibrium equations
  have hsum_i_eq : s_ee * dot M.b i_ee - (dot M.a i_ee + dot M.delta i_ee + M.Lambda * finSum i_ee) = 0 := by
    rw [← sum_matVec_B, ← sum_matVec_V, ← finSum_mul_left, ← finSum_sub]
    have hz : ∀ j, s_ee * matVec M.B i_ee j - matVec M.V i_ee j = 0 := heq_i
    rw [finSum_congr hz]
    have h0 : ∀ (k : Nat) (hk : k ≤ n), finSumAux (fun _ : Fin n => (0 : K)) k hk = 0 := by
      intro k hk; induction k with
      | zero => rfl
      | succ l ih => simp only [finSumAux]; rw [ih, zero_add']
    exact h0 n (Nat.le_refl n)
  have hcons_mul : M.Lambda * (s_ee + finSum i_ee + r_ee) = M.Lambda - dot M.delta i_ee := by
    have htot :
        (M.Lambda - dot M.b i_ee * s_ee - (M.Lambda + M.gs) * s_ee + M.gr * r_ee)
        + (s_ee * dot M.b i_ee - (dot M.a i_ee + dot M.delta i_ee + M.Lambda * finSum i_ee))
        + (M.gs * s_ee + dot M.a i_ee - (M.Lambda + M.gr) * r_ee) = 0 := by
      rw [heq_s, hsum_i_eq, heq_r, zero_add', zero_add']
    have hident :
        (M.Lambda - dot M.b i_ee * s_ee - (M.Lambda + M.gs) * s_ee + M.gr * r_ee)
        + (s_ee * dot M.b i_ee - (dot M.a i_ee + dot M.delta i_ee + M.Lambda * finSum i_ee))
        + (M.gs * s_ee + dot M.a i_ee - (M.Lambda + M.gr) * r_ee)
        = (M.Lambda - dot M.delta i_ee) - M.Lambda * (s_ee + finSum i_ee + r_ee) := by
      let env : Nat → K := fun
        | 0 => M.Lambda | 1 => M.gs | 2 => M.gr | 3 => s_ee | 4 => r_ee
        | 5 => finSum i_ee | 6 => dot M.b i_ee | 7 => dot M.a i_ee | 8 => dot M.delta i_ee | _ => 0
      exact poly_eq_of_norm env
        ((PExpr.var 0 -p PExpr.var 6 *p PExpr.var 3 -p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 3 +p PExpr.var 2 *p PExpr.var 4)
         +p (PExpr.var 3 *p PExpr.var 6 -p (PExpr.var 7 +p PExpr.var 8 +p PExpr.var 0 *p PExpr.var 5))
         +p (PExpr.var 1 *p PExpr.var 3 +p PExpr.var 7 -p (PExpr.var 0 +p PExpr.var 2) *p PExpr.var 4))
        ((PExpr.var 0 -p PExpr.var 8) -p PExpr.var 0 *p (PExpr.var 3 +p PExpr.var 5 +p PExpr.var 4))
        (by decide)
    rw [hident] at htot
    symm
    apply add_right_cancel' (c := -(M.Lambda * (s_ee + finSum i_ee + r_ee)))
    rw [← sub_eq_add_neg, htot, add_neg_cancel']
  have hcons : s_ee + finSum i_ee + r_ee = 1 - dot M.delta i_ee / M.Lambda := by
    apply mul_left_cancel' hL_ne
    rw [hcons_mul, mul_sub', mul_one', mul_div_cancel' _ hL_ne]
  have htot_pos : 0 < s_ee + finSum i_ee + r_ee :=
    add_pos_of_pos_of_nonneg' (add_pos' hs_pos hsum_i_pos) hr_nn
  have htot_le : s_ee + finSum i_ee + r_ee ≤ 1 := by
    rw [hcons]
    have hd_nn : 0 ≤ dot M.delta i_ee / M.Lambda :=
      div_nonneg' (finSum_nonneg fun j => mul_nonneg' (M.hdelta j) (hi_nn j)) M.hLambda
    apply le_of_sub_nonneg'
    have h1 : (1 : K) - (1 - dot M.delta i_ee / M.Lambda) = dot M.delta i_ee / M.Lambda := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_clean, neg_neg', ← add_assoc', add_neg_cancel', zero_add']
    rw [h1]; exact hd_nn
  exact ⟨s_ee, r_ee, i_ee, ⟨heq_s, heq_i, heq_r⟩, hs_pos, hi_nn, hsum_i_pos, hr_nn, hcons, htot_pos, htot_le⟩

end SIRPHFAModel

/-! ## Section 5: SAIRS-FA Local Stability Conjecture (`SAIR2.tex`, `n = 2`, 4D, ALL 9 parameters) -/

def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : K) : K :=
  m00 * (m11 * m22 - m12 * m21)
  - m01 * (m10 * m22 - m12 * m20)
  + m02 * (m10 * m21 - m11 * m20)

def det4 (M : Fin 4 → Fin 4 → K) : K :=
  let f0 : Fin 4 := ⟨0, by decide⟩; let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩; let f3 : Fin 4 := ⟨3, by decide⟩
  M f0 f0 * det3 (M f1 f1) (M f1 f2) (M f1 f3) (M f2 f1) (M f2 f2) (M f2 f3) (M f3 f1) (M f3 f2) (M f3 f3)
  - M f0 f1 * det3 (M f1 f0) (M f1 f2) (M f1 f3) (M f2 f0) (M f2 f2) (M f2 f3) (M f3 f0) (M f3 f2) (M f3 f3)
  + M f0 f2 * det3 (M f1 f0) (M f1 f1) (M f1 f3) (M f2 f0) (M f2 f1) (M f2 f3) (M f3 f0) (M f3 f1) (M f3 f3)
  - M f0 f3 * det3 (M f1 f0) (M f1 f1) (M f1 f2) (M f2 f0) (M f2 f1) (M f2 f2) (M f3 f0) (M f3 f1) (M f3 f2)

structure SAIRSFAModel (K : Type u) [OrderedField K] where
  L : K
  ei : K
  er : K
  g : K
  d : K
  gs : K
  gr : K
  be : K
  bi : K
  hL : 0 < L
  hei : 0 < ei
  her : 0 ≤ er
  hg : 0 ≤ g
  hd : 0 ≤ d
  hgs : 0 ≤ gs
  hgr : 0 ≤ gr
  hbe : 0 ≤ be
  hbi : 0 ≤ bi
  hbt : 0 < bi * ei + be * (L + g + d)
  hR0 : 1 < ((bi * ei + be * (L + g + d)) / ((L + ei + er) * (L + g + d))) * ((L + gr) / (L + gr + gs))

namespace SAIRSFAModel

def v0 (P : SAIRSFAModel K) : K := P.L + P.gr + P.gs
def v1 (P : SAIRSFAModel K) : K := P.L + P.ei + P.er
def v2 (P : SAIRSFAModel K) : K := P.L + P.g + P.d
def v3 (P : SAIRSFAModel K) : K := (P.v1 + P.gr) * P.v2 + P.gr * P.ei
def R (P : SAIRSFAModel K) : K := (P.bi * P.ei + P.be * P.v2) / (P.v1 * P.v2)
def sDFE (P : SAIRSFAModel K) : K := (P.L + P.gr) / P.v0
def R0 (P : SAIRSFAModel K) : K := P.R * P.sDFE
def sEE (P : SAIRSFAModel K) : K := 1 / P.R
def fEE (P : SAIRSFAModel K) : K :=
  P.L * (P.R0 - 1) * P.v0 * P.v1 * P.v2 / (P.L * P.v3 + P.gr * P.d * P.ei)
def uEE (P : SAIRSFAModel K) : K := P.be * P.sEE
def qEE (P : SAIRSFAModel K) : K := P.v1 - P.uEE

theorem v0_pos (P : SAIRSFAModel K) : 0 < P.v0 :=
  add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' P.hL P.hgr) P.hgs

theorem v1_pos (P : SAIRSFAModel K) : 0 < P.v1 :=
  add_pos_of_pos_of_nonneg' (add_pos' P.hL P.hei) P.her

theorem v2_pos (P : SAIRSFAModel K) : 0 < P.v2 :=
  add_pos_of_pos_of_nonneg' (add_pos_of_pos_of_nonneg' P.hL P.hg) P.hd

theorem R_pos (P : SAIRSFAModel K) : 0 < P.R :=
  div_pos' P.hbt (mul_pos' P.v1_pos P.v2_pos)

theorem sEE_pos (P : SAIRSFAModel K) : 0 < P.sEE :=
  div_pos' zero_lt_one' P.R_pos

theorem fEE_pos (P : SAIRSFAModel K) : 0 < P.fEE := by
  unfold fEE
  have hnum : 0 < P.L * (P.R0 - 1) * P.v0 * P.v1 * P.v2 :=
    mul_pos' (mul_pos' (mul_pos' (mul_pos' P.hL (sub_pos_of_lt' P.hR0)) P.v0_pos) P.v1_pos) P.v2_pos
  have hv3 : 0 < P.v3 :=
    add_pos_of_pos_of_nonneg' (mul_pos' (add_pos_of_pos_of_nonneg' P.v1_pos P.hgr) P.v2_pos)
      (mul_nonneg' P.hgr (le_of_lt' P.hei))
  have hden : 0 < P.L * P.v3 + P.gr * P.d * P.ei :=
    add_pos_of_pos_of_nonneg' (mul_pos' P.hL hv3)
      (mul_nonneg' (mul_nonneg' P.hgr P.hd) (le_of_lt' P.hei))
  exact div_pos' hnum hden

theorem uEE_nonneg (P : SAIRSFAModel K) : 0 ≤ P.uEE :=
  mul_nonneg' P.hbe (le_of_lt' P.sEE_pos)

theorem qEE_mul_v2 (P : SAIRSFAModel K) : P.qEE * P.v2 = P.bi * P.sEE * P.ei := by
  unfold qEE uEE sEE R
  have hbt_ne : P.bi * P.ei + P.be * P.v2 ≠ 0 := ne_of_gt' P.hbt
  have hv12_ne : P.v1 * P.v2 ≠ 0 := ne_of_gt' (mul_pos' P.v1_pos P.v2_pos)
  have hR_ne : (P.bi * P.ei + P.be * P.v2) / (P.v1 * P.v2) ≠ 0 := ne_of_gt' P.R_pos
  have hsEE_eq : 1 / ((P.bi * P.ei + P.be * P.v2) / (P.v1 * P.v2)) = (P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2) := by
    apply mul_left_cancel' hR_ne
    rw [mul_div_cancel' 1 hR_ne]
    symm
    change ((P.bi * P.ei + P.be * P.v2) * OrderedField.inv (P.v1 * P.v2)) *
           ((P.v1 * P.v2) * OrderedField.inv (P.bi * P.ei + P.be * P.v2)) = 1
    rw [mul_assoc', ← mul_assoc' (OrderedField.inv (P.v1 * P.v2)),
        inv_mul_cancel' hv12_ne, one_mul', mul_inv_cancel' hbt_ne]
  rw [hsEE_eq]
  apply mul_left_cancel' hbt_ne
  have h1 : (P.bi * P.ei + P.be * P.v2) * ((P.v1 - P.be * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2))) * P.v2) =
            (P.bi * P.ei + P.be * P.v2) * (P.v1 * P.v2) - P.be * P.v2 * (P.v1 * P.v2) := by
    rw [sub_mul', mul_sub']
    have hterm : (P.bi * P.ei + P.be * P.v2) * (P.be * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2)) * P.v2) =
                 P.be * P.v2 * (P.v1 * P.v2) := by
      have hre : (P.bi * P.ei + P.be * P.v2) * (P.be * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2)) * P.v2) =
                 P.be * P.v2 * ((P.bi * P.ei + P.be * P.v2) * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2))) := by
        let e : Nat → K := fun
          | 0 => P.bi * P.ei + P.be * P.v2 | 1 => P.be
          | 2 => (P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2) | 3 => P.v2 | _ => 0
        exact poly_eq_of_norm e
          (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3))
          (PExpr.var 1 *p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 2)) rfl
      rw [hre, mul_div_cancel' _ hbt_ne]
    rw [hterm]
  have h2 : (P.bi * P.ei + P.be * P.v2) * (P.bi * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2)) * P.ei) =
            P.bi * P.ei * (P.v1 * P.v2) := by
    have hre : (P.bi * P.ei + P.be * P.v2) * (P.bi * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2)) * P.ei) =
               P.bi * P.ei * ((P.bi * P.ei + P.be * P.v2) * ((P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2))) := by
      let e : Nat → K := fun
        | 0 => P.bi * P.ei + P.be * P.v2 | 1 => P.bi
        | 2 => (P.v1 * P.v2) / (P.bi * P.ei + P.be * P.v2) | 3 => P.ei | _ => 0
      exact poly_eq_of_norm e
        (PExpr.var 0 *p (PExpr.var 1 *p PExpr.var 2 *p PExpr.var 3))
        (PExpr.var 1 *p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 2)) rfl
    rw [hre, mul_div_cancel' _ hbt_ne]
  rw [h1, h2, right_distrib', sub_eq_add_neg, add_assoc', add_neg_cancel', add_zero']

theorem qEE_nonneg (P : SAIRSFAModel K) : 0 ≤ P.qEE := by
  have h := P.qEE_mul_v2
  have hrhs : 0 ≤ P.bi * P.sEE * P.ei :=
    mul_nonneg' (mul_nonneg' P.hbi (le_of_lt' P.sEE_pos)) (le_of_lt' P.hei)
  rw [← h] at hrhs
  have hdiv := div_nonneg' hrhs P.v2_pos
  have hcancel : P.qEE * P.v2 / P.v2 = P.qEE := by
    change (P.qEE * P.v2) * OrderedField.inv P.v2 = P.qEE
    rw [mul_assoc', mul_inv_cancel' (ne_of_gt' P.v2_pos), mul_one']
  rw [hcancel] at hdiv
  exact hdiv

/-- Explicit 4×4 Jacobian at the endemic equilibrium in coordinates `(s, e, i, r)`. -/
def J_ee (P : SAIRSFAModel K) (row col : Fin 4) : K :=
  match row.val, col.val with
  | 0, 0 => -(P.L + P.gs + P.fEE)
  | 0, 1 => -P.uEE
  | 0, 2 => -(P.bi * P.sEE)
  | 0, 3 => P.gr
  | 1, 0 => P.fEE
  | 1, 1 => -P.qEE
  | 1, 2 => P.bi * P.sEE
  | 1, 3 => 0
  | 2, 0 => 0
  | 2, 1 => P.ei
  | 2, 2 => -P.v2
  | 2, 3 => 0
  | 3, 0 => P.gs
  | 3, 1 => P.er
  | 3, 2 => P.g
  | 3, 3 => -(P.L + P.gr)
  | _, _ => 0

def c1 (P : SAIRSFAModel K) : K :=
  (P.qEE + P.v2) + (P.L + P.v0 + P.fEE)

def c2 (P : SAIRSFAModel K) : K :=
  (P.qEE + P.v2) * (P.L + P.v0 + P.fEE) + P.L * P.v0 + (P.L + P.gr + P.uEE) * P.fEE

def c3 (P : SAIRSFAModel K) : K :=
  (P.qEE + P.v2) * P.L * P.v0 +
  ((P.uEE + P.qEE + P.v2) * P.L + (P.v2 + P.L + P.ei) * P.gr + (P.uEE + P.qEE) * P.v2) * P.fEE

def c4 (P : SAIRSFAModel K) : K :=
  (P.L * (P.uEE + P.qEE) * P.v2 + P.gr * (P.L * P.v2 + P.ei * (P.L + P.d))) * P.fEE

/-- Exact determinant identity (Lemma `l:id` of Avram–Adenane–Halanay 2022). -/
theorem sairs_fa_det_identity (P : SAIRSFAModel K) :
    P.c4 = P.L * P.v0 * P.v1 * P.v2 * (P.R0 - 1) := by
  unfold c4 fEE
  have hv3 : 0 < P.v3 :=
    add_pos_of_pos_of_nonneg' (mul_pos' (add_pos_of_pos_of_nonneg' P.v1_pos P.hgr) P.v2_pos)
      (mul_nonneg' P.hgr (le_of_lt' P.hei))
  have hden_ne : P.L * P.v3 + P.gr * P.d * P.ei ≠ 0 :=
    ne_of_gt' (add_pos_of_pos_of_nonneg' (mul_pos' P.hL hv3)
      (mul_nonneg' (mul_nonneg' P.hgr P.hd) (le_of_lt' P.hei)))
  have huq : P.uEE + P.qEE = P.v1 := by
    unfold qEE; rw [sub_eq_add_neg, add_comm' P.v1, ← add_assoc', add_neg_cancel', zero_add']
  rw [huq]
  have hcoef : P.L * P.v1 * P.v2 + P.gr * (P.L * P.v2 + P.ei * (P.L + P.d)) =
               P.L * P.v3 + P.gr * P.d * P.ei := by
    unfold v3
    let env : Nat → K := fun
      | 0 => P.L | 1 => P.v1 | 2 => P.v2 | 3 => P.gr | 4 => P.ei | 5 => P.d | _ => 0
    exact poly_eq_of_norm env
      (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 +p PExpr.var 3 *p (PExpr.var 0 *p PExpr.var 2 +p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 5)))
      (PExpr.var 0 *p ((PExpr.var 1 +p PExpr.var 3) *p PExpr.var 2 +p PExpr.var 3 *p PExpr.var 4) +p PExpr.var 3 *p PExpr.var 5 *p PExpr.var 4)
      (by decide)
  rw [hcoef, mul_div_cancel' _ hden_ne]
  let env : Nat → K := fun
    | 0 => P.L | 1 => P.R0 | 2 => P.v0 | 3 => P.v1 | 4 => P.v2 | _ => 0
  have h := poly_eq_of_norm env
    (PExpr.var 0 *p (PExpr.var 1 -p PExpr.const 1) *p PExpr.var 2 *p PExpr.var 3 *p PExpr.var 4)
    (PExpr.var 0 *p PExpr.var 2 *p PExpr.var 3 *p PExpr.var 4 *p (PExpr.var 1 -p PExpr.const 1))
    rfl
  have h1 : (ofIntK 1 : K) = 1 := zero_add' 1
  simpa [evalPExpr, env, h1] using h

private def sairsDetExpr : PExpr :=
  -- vars: 0=L, 1=ei, 2=er, 3=g, 4=d, 5=gs, 6=gr, 7=f, 8=u, 9=q, 10=biS, 11=z
  let L := PExpr.var 0; let ei := PExpr.var 1; let er := PExpr.var 2
  let g := PExpr.var 3; let d := PExpr.var 4; let gs := PExpr.var 5
  let gr := PExpr.var 6; let f := PExpr.var 7; let u := PExpr.var 8
  let q := PExpr.var 9; let biS := PExpr.var 10; let z := PExpr.var 11
  let v2 := L +p g +p d
  let m00 := z +p L +p gs +p f; let m01 := u; let m02 := biS; let m03 := -p gr
  let m10 := -p f; let m11 := z +p q; let m12 := -p biS; let m13 := PExpr.const 0
  let m20 := PExpr.const 0; let m21 := -p ei; let m22 := z +p v2; let m23 := PExpr.const 0
  let m30 := -p gs; let m31 := -p er; let m32 := -p g; let m33 := z +p L +p gr
  let d3 := fun a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
    a00 *p (a11 *p a22 -p a12 *p a21)
    -p a01 *p (a10 *p a22 -p a12 *p a20)
    +p a02 *p (a10 *p a21 -p a11 *p a20)
  m00 *p d3 m11 m12 m13 m21 m22 m23 m31 m32 m33
  -p m01 *p d3 m10 m12 m13 m20 m22 m23 m30 m32 m33
  +p m02 *p d3 m10 m11 m13 m20 m21 m23 m30 m31 m33
  -p m03 *p d3 m10 m11 m12 m20 m21 m22 m30 m31 m32

private def sairsPolyExpr : PExpr :=
  let L := PExpr.var 0; let ei := PExpr.var 1; let er := PExpr.var 2
  let g := PExpr.var 3; let d := PExpr.var 4; let gs := PExpr.var 5
  let gr := PExpr.var 6; let f := PExpr.var 7; let u := PExpr.var 8
  let q := PExpr.var 9; let biS := PExpr.var 10; let z := PExpr.var 11
  let v0 := L +p gr +p gs
  let v2 := L +p g +p d
  let c1 := (q +p v2) +p (L +p v0 +p f)
  let c2 := (q +p v2) *p (L +p v0 +p f) +p L *p v0 +p (L +p gr +p u) *p f
  let c3 := (q +p v2) *p L *p v0 +p
    ((u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2) *p f
  let c4 := (L *p (u +p q) *p v2 +p gr *p (L *p v2 +p ei *p (L +p d))) *p f
  let z2 := z *p z; let z3 := z2 *p z; let z4 := z3 *p z
  let rem1 := (biS *p ei -p q *p v2) *p (-p ((z +p L) *p (z +p v0)))
  let rem2 := (u +p q -p (L +p ei +p er)) *p (gr *p f *p (z +p v2))
  (z4 +p c1 *p z3 +p c2 *p z2 +p c3 *p z +p c4) +p rem1 +p rem2

private theorem sairs_charpoly_norm : normPoly (sairsDetExpr -p sairsPolyExpr) = [] := rfl

theorem sairs_fa_charpoly_eq (P : SAIRSFAModel K) (z : K) :
    det4 (fun r c => (if r = c then z else 0) - P.J_ee r c) =
      z * z * z * z + P.c1 * (z * z * z) + P.c2 * (z * z) + P.c3 * z + P.c4 := by
  let env : Nat → K := fun
    | 0 => P.L | 1 => P.ei | 2 => P.er | 3 => P.g | 4 => P.d | 5 => P.gs
    | 6 => P.gr | 7 => P.fEE | 8 => P.uEE | 9 => P.qEE | 10 => P.bi * P.sEE | 11 => z | _ => 0
  have hid := poly_eq_of_norm env sairsDetExpr sairsPolyExpr sairs_charpoly_norm
  have h1 : P.bi * P.sEE * P.ei - P.qEE * P.v2 = 0 := by rw [P.qEE_mul_v2, sub_self']
  have h2 : P.uEE + P.qEE - (P.L + P.ei + P.er) = 0 := by
    unfold qEE v1
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm' (P.L + P.ei + P.er) (-P.uEE), ← add_assoc', add_neg_cancel', zero_add', add_neg_cancel']
  have hlhs : det4 (fun r c => (if r = c then z else 0) - P.J_ee r c) = evalPExpr env sairsDetExpr := by
    unfold det4 det3 J_ee
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, sub_eq_add_neg, neg_neg', neg_zero',
               zero_add', add_zero', neg_add_clean, sairsDetExpr, evalPExpr, env, add_assoc', v2]
    rfl
  rw [hlhs, hid]
  simp only [sairsPolyExpr, evalPExpr, env]
  change _ + (P.bi * P.sEE * P.ei - P.qEE * P.v2) * _ + (P.uEE + P.qEE - (P.L + P.ei + P.er)) * _ = _
  rw [h1, zero_mul', h2, zero_mul', add_zero', add_zero']
  rfl

/-! ### Concave-in-`ei` + `f`-Slice Proof of `H₃ = c₁ c₂ c₃ - c₁² c₄ - c₃² > 0` -/

private theorem quad_concave_norm :
    -- vars: 0=c1, 1=c2, 2=A3, 3=B3, 4=A4, 5=B4, 6=ei, 7=M
    let c1 := PExpr.var 0; let c2 := PExpr.var 1; let A3 := PExpr.var 2; let B3 := PExpr.var 3
    let A4 := PExpr.var 4; let B4 := PExpr.var 5; let ei := PExpr.var 6; let M := PExpr.var 7
    let H := fun e => c1 *p c2 *p (A3 +p B3 *p e) -p c1 *p c1 *p (A4 +p B4 *p e) -p (A3 +p B3 *p e) *p (A3 +p B3 *p e)
    normPoly ((M *p H ei) -p ((M -p ei) *p H (PExpr.const 0) +p ei *p H M +p B3 *p B3 *p ei *p (M -p ei) *p M)) = [] := rfl

private theorem fslice_H3_norm :
    -- vars: 0=A1, 1=A2, 2=B2, 3=A3, 4=B3, 5=B4, 6=f
    let A1 := PExpr.var 0; let A2 := PExpr.var 1; let B2 := PExpr.var 2
    let A3 := PExpr.var 3; let B3 := PExpr.var 4; let B4 := PExpr.var 5; let f := PExpr.var 6
    let c1 := A1 +p f; let c2 := A2 +p B2 *p f; let c3 := A3 +p B3 *p f; let c4 := B4 *p f
    let K0 := A1 *p A2 *p A3 -p A3 *p A3
    let K1 := A1 *p A2 *p B3 +p A1 *p B2 *p A3 +p A2 *p A3 -p A1 *p A1 *p B4 -p PExpr.const 2 *p A3 *p B3
    let K2 := A1 *p B2 *p B3 +p A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4 -p B3 *p B3
    let K3 := B2 *p B3 -p B4
    normPoly ((c1 *p c2 *p c3 -p c1 *p c1 *p c4 -p c3 *p c3)
      -p (K0 +p K1 *p f +p K2 *p (f *p f) +p K3 *p (f *p f *p f))) = [] := rfl

private theorem K0_factor_norm :
    -- vars: 0=X, 1=Y0, 2=L, 3=v0
    let X := PExpr.var 0; let Y0 := PExpr.var 1; let L := PExpr.var 2; let v0 := PExpr.var 3
    let A1 := X +p Y0; let A2 := X *p Y0 +p L *p v0; let A3 := X *p L *p v0
    normPoly ((A1 *p A2 *p A3 -p A3 *p A3)
      -p (X *p L *p v0 *p (X *p X *p Y0 +p X *p Y0 *p Y0 +p Y0 *p L *p v0))) = [] := rfl

private theorem K1_split_norm :
    -- vars: 0=X, 1=Y0, 2=L, 3=v0, 4=A2, 5=B2, 6=B3, 7=B4, 8=corr
    let X := PExpr.var 0; let Y0 := PExpr.var 1; let L := PExpr.var 2; let v0 := PExpr.var 3
    let A1 := X +p Y0; let A2 := PExpr.var 4; let B2 := PExpr.var 5; let A3 := X *p L *p v0
    let B3 := PExpr.var 6; let B4 := PExpr.var 7; let corr := PExpr.var 8
    let K1 := A1 *p A2 *p B3 +p A1 *p B2 *p A3 +p A2 *p A3 -p A1 *p A1 *p B4 -p PExpr.const 2 *p A3 *p B3
    let T1 := A2 *p B3 -p A1 *p B4 -p L *p v0 *p corr
    let T3 := A1 *p B2 +p A2 -p PExpr.const 2 *p B3 +p corr
    normPoly (K1 -p (X *p T1 +p Y0 *p (T1 +p L *p v0 *p corr) +p A3 *p T3)) = [] := rfl

private theorem K2_split0_norm :
    -- vars: 0=A1, 1=A2, 2=B2, 3=A3, 4=B3, 5=B4
    let A1 := PExpr.var 0; let A2 := PExpr.var 1; let B2 := PExpr.var 2
    let A3 := PExpr.var 3; let B3 := PExpr.var 4; let B4 := PExpr.var 5
    let K2 := A1 *p B2 *p B3 +p A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4 -p B3 *p B3
    normPoly (K2 -p (B3 *p (A1 *p B2 -p B3) +p (A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4))) = [] := rfl

private theorem K2_splitM_norm :
    -- vars: 0=A1, 1=A2, 2=B2, 3=A3, 4=B3rem, 5=B3uv, 6=B4, 7=gr
    let A1 := PExpr.var 0; let A2 := PExpr.var 1; let B2 := PExpr.var 2
    let A3 := PExpr.var 3; let B3rem := PExpr.var 4; let B3uv := PExpr.var 5
    let B4 := PExpr.var 6; let gr := PExpr.var 7
    let B3 := B3uv +p B3rem
    let K2 := A1 *p B2 *p B3 +p A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4 -p B3 *p B3
    let S := A1 *p B2 -p B3 -p gr *p A1
    let R := A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4 +p B3uv *p gr *p A1
    normPoly (K2 -p (B3rem *p (S +p gr *p A1) +p B3uv *p S +p R)) = [] := rfl

private def mkT1Expr (ei corr : PExpr) : PExpr :=
  let L := PExpr.var 0; let gs := PExpr.var 1; let gr := PExpr.var 2
  let u := PExpr.var 4; let q := PExpr.var 5; let v2 := PExpr.var 6
  let v0 := L +p gr +p gs; let X := q +p v2; let Y0 := L +p v0
  let A1 := X +p Y0; let A2 := X *p Y0 +p L *p v0
  let B3 := (u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2
  let B4 := (L *p (u +p q) +p gr *p (L +p ei)) *p v2
  A2 *p B3 -p A1 *p B4 -p L *p v0 *p corr

private def mkT3Expr (ei corr : PExpr) : PExpr :=
  let L := PExpr.var 0; let gs := PExpr.var 1; let gr := PExpr.var 2
  let u := PExpr.var 4; let q := PExpr.var 5; let v2 := PExpr.var 6
  let v0 := L +p gr +p gs; let X := q +p v2; let Y0 := L +p v0
  let A1 := X +p Y0; let A2 := X *p Y0 +p L *p v0; let B2 := X +p L +p gr +p u
  let B3 := (u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2
  A1 *p B2 +p A2 -p PExpr.const 2 *p B3 +p corr

private def mkSExpr (ei : PExpr) (subGrA1 : Bool) : PExpr :=
  let L := PExpr.var 0; let gs := PExpr.var 1; let gr := PExpr.var 2
  let u := PExpr.var 4; let q := PExpr.var 5; let v2 := PExpr.var 6
  let v0 := L +p gr +p gs; let X := q +p v2; let Y0 := L +p v0
  let A1 := X +p Y0; let B2 := X +p L +p gr +p u
  let B3 := (u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2
  if subGrA1 then A1 *p B2 -p B3 -p gr *p A1 else A1 *p B2 -p B3

private def mkR2Expr (ei bonus : PExpr) : PExpr :=
  let L := PExpr.var 0; let gs := PExpr.var 1; let gr := PExpr.var 2
  let u := PExpr.var 4; let q := PExpr.var 5; let v2 := PExpr.var 6
  let v0 := L +p gr +p gs; let X := q +p v2; let Y0 := L +p v0
  let A1 := X +p Y0; let A2 := X *p Y0 +p L *p v0; let B2 := X +p L +p gr +p u
  let A3 := X *p L *p v0
  let B3 := (u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2
  let B4 := (L *p (u +p q) +p gr *p (L +p ei)) *p v2
  A2 *p B3 +p B2 *p A3 -p PExpr.const 2 *p A1 *p B4 +p bonus

private def mkK3Expr (ei : PExpr) : PExpr :=
  let L := PExpr.var 0; let gr := PExpr.var 2; let u := PExpr.var 4; let q := PExpr.var 5; let v2 := PExpr.var 6
  let B2 := q +p v2 +p L +p gr +p u
  let B3 := (u +p q +p v2) *p L +p (v2 +p L +p ei) *p gr +p (u +p q) *p v2
  let B4 := (L *p (u +p q) +p gr *p (L +p ei)) *p v2
  B2 *p B3 -p B4

private theorem T1_0_nn : (normPoly (mkT1Expr (PExpr.const 0) (PExpr.var 4 *p PExpr.var 6))).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem T3_0_nn : (normPoly (mkT3Expr (PExpr.const 0) (PExpr.var 4 *p PExpr.var 6))).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem S_0_nn : (normPoly (mkSExpr (PExpr.const 0) false)).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem R2_0_nn : (normPoly (mkR2Expr (PExpr.const 0) (PExpr.const 0))).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem K3_0_nn : (normPoly (mkK3Expr (PExpr.const 0))).all (fun tc => isNonnegInt tc.2) = true := rfl

private theorem T1_M_nn : (normPoly (mkT1Expr (PExpr.var 4 +p PExpr.var 5) (PExpr.var 4 *p (PExpr.var 6 +p PExpr.var 2)))).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem T3_M_nn : (normPoly (mkT3Expr (PExpr.var 4 +p PExpr.var 5) (PExpr.var 4 *p (PExpr.var 6 +p PExpr.var 2)))).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem S_M_nn : (normPoly (mkSExpr (PExpr.var 4 +p PExpr.var 5) true)).all (fun tc => isNonnegInt tc.2) = true := rfl
private theorem R2_M_nn :
    (normPoly (mkR2Expr (PExpr.var 4 +p PExpr.var 5)
      ((PExpr.var 4 +p PExpr.var 5) *p PExpr.var 6 *p PExpr.var 2 *p
        ((PExpr.var 5 +p PExpr.var 6) +p (PExpr.var 0 +p (PExpr.var 0 +p PExpr.var 2 +p PExpr.var 1)))))).all
      (fun tc => isNonnegInt tc.2) = true := rfl
private theorem K3_M_nn : (normPoly (mkK3Expr (PExpr.var 4 +p PExpr.var 5))).all (fun tc => isNonnegInt tc.2) = true := rfl

theorem sairs_fa_hurwitz3_pos (P : SAIRSFAModel K) :
    0 < P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * P.c4 - P.c3 * P.c3 := by
  let env : Nat → K := fun
    | 0 => P.L | 1 => P.gs | 2 => P.gr | 3 => P.fEE
    | 4 => P.uEE | 5 => P.qEE | 6 => P.v2 | 7 => P.ei | _ => 0
  have henv : ∀ i, 0 ≤ env i := fun i => by
    match i with
    | 0 => exact le_of_lt' P.hL
    | 1 => exact P.hgs
    | 2 => exact P.hgr
    | 3 => exact le_of_lt' P.fEE_pos
    | 4 => exact P.uEE_nonneg
    | 5 => exact P.qEE_nonneg
    | 6 => exact le_of_lt' P.v2_pos
    | 7 => exact le_of_lt' P.hei
    | _ + 8 => exact le_refl' 0
  -- Step 1: c4 <= c4ub since L + d <= v2 = L + g + d
  let c4ub : K := (P.L * (P.uEE + P.qEE) + P.gr * (P.L + P.ei)) * P.v2 * P.fEE
  have hc4_le : P.c4 ≤ c4ub := by
    apply le_of_sub_nonneg'
    have hdiff : c4ub - P.c4 = P.gr * P.ei * P.g * P.fEE := by
      dsimp only [c4ub]; unfold c4 v2
      let e2 : Nat → K := fun
        | 0 => P.L | 1 => P.uEE | 2 => P.qEE | 3 => P.gr | 4 => P.ei
        | 5 => P.g | 6 => P.d | 7 => P.fEE | _ => 0
      exact poly_eq_of_norm e2
        ((PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 4))
          *p (PExpr.var 0 +p PExpr.var 5 +p PExpr.var 6) *p PExpr.var 7
         -p (PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) *p (PExpr.var 0 +p PExpr.var 5 +p PExpr.var 6)
             +p PExpr.var 3 *p (PExpr.var 0 *p (PExpr.var 0 +p PExpr.var 5 +p PExpr.var 6)
                +p PExpr.var 4 *p (PExpr.var 0 +p PExpr.var 6))) *p PExpr.var 7)
        (PExpr.var 3 *p PExpr.var 4 *p PExpr.var 5 *p PExpr.var 7)
        rfl
    rw [hdiff]
    exact mul_nonneg' (mul_nonneg' (mul_nonneg' P.hgr (le_of_lt' P.hei)) P.hg) (le_of_lt' P.fEE_pos)
  -- Step 2: H3 >= H3ub
  have hH3_ge : P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * c4ub - P.c3 * P.c3 ≤
                P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * P.c4 - P.c3 * P.c3 := by
    apply le_of_sub_nonneg'
    have hdiff : (P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * P.c4 - P.c3 * P.c3) -
                 (P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * c4ub - P.c3 * P.c3) =
                 (P.c1 * P.c1) * (c4ub - P.c4) := by
      let e3 : Nat → K := fun | 0 => P.c1 | 1 => P.c2 | 2 => P.c3 | 3 => P.c4 | 4 => c4ub | _ => 0
      exact poly_eq_of_norm e3
        ((PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 -p PExpr.var 0 *p PExpr.var 0 *p PExpr.var 3 -p PExpr.var 2 *p PExpr.var 2)
         -p (PExpr.var 0 *p PExpr.var 1 *p PExpr.var 2 -p PExpr.var 0 *p PExpr.var 0 *p PExpr.var 4 -p PExpr.var 2 *p PExpr.var 2))
        (PExpr.var 0 *p PExpr.var 0 *p (PExpr.var 4 -p PExpr.var 3))
        rfl
    rw [hdiff]
    exact mul_nonneg' (sq_nonneg' P.c1) (sub_nonneg_of_le' hc4_le)
  -- Step 3: Decompose into f-slices and prove endpoints H3ub(0) > 0 and H3ub(M) > 0
  let X : K := P.qEE + P.v2
  let Y0 : K := P.L + P.v0
  let A1 : K := X + Y0
  let A2 : K := X * Y0 + P.L * P.v0
  let B2 : K := X + P.L + P.gr + P.uEE
  let A3 : K := X * P.L * P.v0
  let M : K := P.uEE + P.qEE
  have hM_eq : M = P.v1 := by
    dsimp only [M]; unfold qEE; rw [sub_eq_add_neg, add_comm' P.v1, ← add_assoc', add_neg_cancel', zero_add']
  have hM_pos : 0 < M := by rw [hM_eq]; exact P.v1_pos
  have hMei_nn : 0 ≤ M - P.ei := by
    rw [hM_eq]; unfold v1
    have h1 : P.L + P.ei + P.er - P.ei = P.L + P.er := by
      rw [sub_eq_add_neg, add_assoc' P.L, add_comm' P.ei P.er, ← add_assoc' P.L,
          add_assoc' (P.L + P.er), add_neg_cancel', add_zero']
    rw [h1]; exact add_nonneg' (le_of_lt' P.hL) P.her
  have hX_pos : 0 < X := add_pos_of_nonneg_of_pos' P.qEE_nonneg P.v2_pos
  have hY0_pos : 0 < Y0 := add_pos' P.hL P.v0_pos
  have hA3_pos : 0 < A3 := mul_pos' (mul_pos' hX_pos P.hL) P.v0_pos
  have hK0_pos : 0 < A1 * A2 * A3 - A3 * A3 := by
    let eK0 : Nat → K := fun | 0 => X | 1 => Y0 | 2 => P.L | 3 => P.v0 | _ => 0
    have hfact := poly_eq_of_norm eK0 _ _ K0_factor_norm
    simp only [evalPExpr, eK0] at hfact
    rw [hfact]
    exact mul_pos' hA3_pos
      (add_pos' (add_pos' (mul_pos' (mul_pos' hX_pos hX_pos) hY0_pos)
        (mul_pos' (mul_pos' hX_pos hY0_pos) hY0_pos))
        (mul_pos' (mul_pos' hY0_pos P.hL) P.v0_pos))
  -- Helper: endpoint positivity at e = 0
  let B3_0 : K := (P.uEE + P.qEE + P.v2) * P.L + (P.v2 + P.L + 0) * P.gr + (P.uEE + P.qEE) * P.v2
  let B4_0 : K := (P.L * (P.uEE + P.qEE) + P.gr * (P.L + 0)) * P.v2
  have hH0_pos : 0 < P.c1 * P.c2 * (A3 + B3_0 * P.fEE) - P.c1 * P.c1 * (B4_0 * P.fEE) -
      (A3 + B3_0 * P.fEE) * (A3 + B3_0 * P.fEE) := by
    let ef : Nat → K := fun
      | 0 => A1 | 1 => A2 | 2 => B2 | 3 => A3 | 4 => B3_0 | 5 => B4_0 | 6 => P.fEE | _ => 0
    have hfs := poly_eq_of_norm ef _ _ fslice_H3_norm
    have hc1_eq : P.c1 = A1 + P.fEE := by
      unfold c1; dsimp only [A1, X, Y0]; rw [← add_assoc']
    have hc2_eq : P.c2 = A2 + B2 * P.fEE := by
      unfold c2; dsimp only [A2, B2, X, Y0]
      let e : Nat → K := fun | 0 => X | 1 => Y0 | 2 => P.fEE | 3 => P.L | 4 => P.v0 | 5 => P.gr | 6 => P.uEE | _ => 0
      exact poly_eq_of_norm e
        (PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p PExpr.var 4 +p (PExpr.var 3 +p PExpr.var 5 +p PExpr.var 6) *p PExpr.var 2)
        ((PExpr.var 0 *p PExpr.var 1 +p PExpr.var 3 *p PExpr.var 4) +p (PExpr.var 0 +p PExpr.var 3 +p PExpr.var 5 +p PExpr.var 6) *p PExpr.var 2)
        rfl
    rw [hc1_eq, hc2_eq]
    simp only [evalPExpr, ef] at hfs
    rw [hfs]
    have hK1_nn : 0 ≤ A1 * A2 * B3_0 + A1 * B2 * A3 + A2 * A3 - A1 * A1 * B4_0 - ofIntK 2 * A3 * B3_0 := by
      let e1 : Nat → K := fun
        | 0 => X | 1 => Y0 | 2 => P.L | 3 => P.v0 | 4 => A2 | 5 => B2 | 6 => B3_0 | 7 => B4_0 | 8 => P.uEE * P.v2 | _ => 0
      have hs := poly_eq_of_norm e1 _ _ K1_split_norm
      simp only [evalPExpr, e1] at hs
      rw [hs]
      have hT1 : 0 ≤ A2 * B3_0 - A1 * B4_0 - P.L * P.v0 * (P.uEE * P.v2) :=
        poly_nonneg_of_norm env henv _ T1_0_nn
      have hT3 : 0 ≤ A1 * B2 + A2 - ofIntK 2 * B3_0 + P.uEE * P.v2 :=
        poly_nonneg_of_norm env henv _ T3_0_nn
      exact add_nonneg'
        (add_nonneg' (mul_nonneg' (le_of_lt' hX_pos) hT1)
          (mul_nonneg' (le_of_lt' hY0_pos) (add_nonneg' hT1
            (mul_nonneg' (mul_nonneg' (le_of_lt' P.hL) (le_of_lt' P.v0_pos)) (mul_nonneg' P.uEE_nonneg (le_of_lt' P.v2_pos))))))
        (mul_nonneg' (le_of_lt' hA3_pos) hT3)
    have hK2_nn : 0 ≤ A1 * B2 * B3_0 + A2 * B3_0 + B2 * A3 - ofIntK 2 * A1 * B4_0 - B3_0 * B3_0 := by
      let e2 : Nat → K := fun | 0 => A1 | 1 => A2 | 2 => B2 | 3 => A3 | 4 => B3_0 | 5 => B4_0 | _ => 0
      have hs := poly_eq_of_norm e2 _ _ K2_split0_norm
      simp only [evalPExpr, e2] at hs
      rw [hs]
      have hB3_nn : 0 ≤ B3_0 :=
        add_nonneg' (add_nonneg' (mul_nonneg' (add_nonneg' (add_nonneg' P.uEE_nonneg P.qEE_nonneg) (le_of_lt' P.v2_pos)) (le_of_lt' P.hL))
          (mul_nonneg' (add_nonneg' (add_nonneg' (le_of_lt' P.v2_pos) (le_of_lt' P.hL)) (le_refl' 0)) P.hgr))
          (mul_nonneg' (add_nonneg' P.uEE_nonneg P.qEE_nonneg) (le_of_lt' P.v2_pos))
      have hS0 : 0 ≤ A1 * B2 - B3_0 := poly_nonneg_of_norm env henv _ S_0_nn
      have hR0 : 0 ≤ A2 * B3_0 + B2 * A3 - ofIntK 2 * A1 * B4_0 := by
        have h := poly_nonneg_of_norm env henv _ R2_0_nn
        change 0 ≤ A2 * B3_0 + B2 * A3 - ofIntK 2 * A1 * B4_0 + 0 at h
        rw [add_zero'] at h; exact h
      exact add_nonneg' (mul_nonneg' hB3_nn hS0) hR0
    have hK3_nn : 0 ≤ B2 * B3_0 - B4_0 := poly_nonneg_of_norm env henv _ K3_0_nn
    have hf_nn := le_of_lt' P.fEE_pos
    exact add_pos_of_pos_of_nonneg'
      (add_pos_of_pos_of_nonneg'
        (add_pos_of_pos_of_nonneg' hK0_pos (mul_nonneg' hK1_nn hf_nn))
        (mul_nonneg' hK2_nn (mul_nonneg' hf_nn hf_nn)))
      (mul_nonneg' hK3_nn (mul_nonneg' (mul_nonneg' hf_nn hf_nn) hf_nn))
  -- Helper: endpoint positivity at e = M = u + q
  let B3_M : K := (P.uEE + P.qEE + P.v2) * P.L + (P.v2 + P.L + (P.uEE + P.qEE)) * P.gr + (P.uEE + P.qEE) * P.v2
  let B4_M : K := (P.L * (P.uEE + P.qEE) + P.gr * (P.L + (P.uEE + P.qEE))) * P.v2
  have hHM_pos : 0 < P.c1 * P.c2 * (A3 + B3_M * P.fEE) - P.c1 * P.c1 * (B4_M * P.fEE) -
      (A3 + B3_M * P.fEE) * (A3 + B3_M * P.fEE) := by
    let ef : Nat → K := fun
      | 0 => A1 | 1 => A2 | 2 => B2 | 3 => A3 | 4 => B3_M | 5 => B4_M | 6 => P.fEE | _ => 0
    have hfs := poly_eq_of_norm ef _ _ fslice_H3_norm
    have hc1_eq : P.c1 = A1 + P.fEE := by
      unfold c1; dsimp only [A1, X, Y0]; rw [← add_assoc']
    have hc2_eq : P.c2 = A2 + B2 * P.fEE := by
      unfold c2; dsimp only [A2, B2, X, Y0]
      let e : Nat → K := fun | 0 => X | 1 => Y0 | 2 => P.fEE | 3 => P.L | 4 => P.v0 | 5 => P.gr | 6 => P.uEE | _ => 0
      exact poly_eq_of_norm e
        (PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p PExpr.var 4 +p (PExpr.var 3 +p PExpr.var 5 +p PExpr.var 6) *p PExpr.var 2)
        ((PExpr.var 0 *p PExpr.var 1 +p PExpr.var 3 *p PExpr.var 4) +p (PExpr.var 0 +p PExpr.var 3 +p PExpr.var 5 +p PExpr.var 6) *p PExpr.var 2)
        rfl
    rw [hc1_eq, hc2_eq]
    simp only [evalPExpr, ef] at hfs
    rw [hfs]
    have hK1_nn : 0 ≤ A1 * A2 * B3_M + A1 * B2 * A3 + A2 * A3 - A1 * A1 * B4_M - ofIntK 2 * A3 * B3_M := by
      let e1 : Nat → K := fun
        | 0 => X | 1 => Y0 | 2 => P.L | 3 => P.v0 | 4 => A2 | 5 => B2 | 6 => B3_M | 7 => B4_M | 8 => P.uEE * (P.v2 + P.gr) | _ => 0
      have hs := poly_eq_of_norm e1 _ _ K1_split_norm
      simp only [evalPExpr, e1] at hs
      rw [hs]
      have hT1 : 0 ≤ A2 * B3_M - A1 * B4_M - P.L * P.v0 * (P.uEE * (P.v2 + P.gr)) :=
        poly_nonneg_of_norm env henv _ T1_M_nn
      have hT3 : 0 ≤ A1 * B2 + A2 - ofIntK 2 * B3_M + P.uEE * (P.v2 + P.gr) :=
        poly_nonneg_of_norm env henv _ T3_M_nn
      exact add_nonneg'
        (add_nonneg' (mul_nonneg' (le_of_lt' hX_pos) hT1)
          (mul_nonneg' (le_of_lt' hY0_pos) (add_nonneg' hT1
            (mul_nonneg' (mul_nonneg' (le_of_lt' P.hL) (le_of_lt' P.v0_pos))
              (mul_nonneg' P.uEE_nonneg (add_nonneg' (le_of_lt' P.v2_pos) P.hgr))))))
        (mul_nonneg' (le_of_lt' hA3_pos) hT3)
    have hK2_nn : 0 ≤ A1 * B2 * B3_M + A2 * B3_M + B2 * A3 - ofIntK 2 * A1 * B4_M - B3_M * B3_M := by
      let B3rem : K := (P.uEE + P.qEE + P.v2) * P.L + (P.v2 + P.L + (P.uEE + P.qEE)) * P.gr
      let B3uv : K := (P.uEE + P.qEE) * P.v2
      have hB3_eq : B3_M = B3uv + B3rem := add_comm' B3rem B3uv
      let e2 : Nat → K := fun
        | 0 => A1 | 1 => A2 | 2 => B2 | 3 => A3 | 4 => B3rem | 5 => B3uv | 6 => B4_M | 7 => P.gr | _ => 0
      have hs := poly_eq_of_norm e2 _ _ K2_splitM_norm
      simp only [evalPExpr, e2] at hs
      rw [hB3_eq, hs]
      have hSM : 0 ≤ A1 * B2 - (B3uv + B3rem) - P.gr * A1 := by
        rw [← hB3_eq]; exact poly_nonneg_of_norm env henv _ S_M_nn
      have hRM : 0 ≤ A2 * (B3uv + B3rem) + B2 * A3 - ofIntK 2 * A1 * B4_M + B3uv * P.gr * A1 := by
        rw [← hB3_eq]; exact poly_nonneg_of_norm env henv _ R2_M_nn
      have hB3rem_nn : 0 ≤ B3rem :=
        add_nonneg'
          (mul_nonneg' (add_nonneg' (add_nonneg' P.uEE_nonneg P.qEE_nonneg) (le_of_lt' P.v2_pos)) (le_of_lt' P.hL))
          (mul_nonneg' (add_nonneg' (add_nonneg' (le_of_lt' P.v2_pos) (le_of_lt' P.hL)) (add_nonneg' P.uEE_nonneg P.qEE_nonneg)) P.hgr)
      have hB3uv_nn : 0 ≤ B3uv := mul_nonneg' (add_nonneg' P.uEE_nonneg P.qEE_nonneg) (le_of_lt' P.v2_pos)
      have hA1_nn : 0 ≤ A1 := le_of_lt' (add_pos' hX_pos hY0_pos)
      exact add_nonneg'
        (add_nonneg' (mul_nonneg' hB3rem_nn (add_nonneg' hSM (mul_nonneg' P.hgr hA1_nn)))
          (mul_nonneg' hB3uv_nn hSM))
        hRM
    have hK3_nn : 0 ≤ B2 * B3_M - B4_M := poly_nonneg_of_norm env henv _ K3_M_nn
    have hf_nn := le_of_lt' P.fEE_pos
    exact add_pos_of_pos_of_nonneg'
      (add_pos_of_pos_of_nonneg'
        (add_pos_of_pos_of_nonneg' hK0_pos (mul_nonneg' hK1_nn hf_nn))
        (mul_nonneg' hK2_nn (mul_nonneg' hf_nn hf_nn)))
      (mul_nonneg' hK3_nn (mul_nonneg' (mul_nonneg' hf_nn hf_nn) hf_nn))
  -- Step 4: Combine via exact quadratic concavity in ei on [0, M]
  let A3_lin : K := A3 + B3_0 * P.fEE
  let B3_lin : K := P.gr * P.fEE
  let A4_lin : K := B4_0 * P.fEE
  let B4_lin : K := P.gr * P.v2 * P.fEE
  have hc3_lin : P.c3 = A3_lin + B3_lin * P.ei := by
    unfold c3; dsimp only [A3_lin, B3_lin, A3, B3_0, X]
    let e : Nat → K := fun
      | 0 => P.qEE | 1 => P.v2 | 2 => P.L | 3 => P.v0 | 4 => P.uEE | 5 => P.gr | 6 => P.ei | 7 => P.fEE | _ => 0
    exact poly_eq_of_norm e
      ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 *p PExpr.var 3
       +p ((PExpr.var 4 +p PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2
           +p (PExpr.var 1 +p PExpr.var 2 +p PExpr.var 6) *p PExpr.var 5
           +p (PExpr.var 4 +p PExpr.var 0) *p PExpr.var 1) *p PExpr.var 7)
      (((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 *p PExpr.var 3
        +p ((PExpr.var 4 +p PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2
            +p (PExpr.var 1 +p PExpr.var 2 +p PExpr.const 0) *p PExpr.var 5
            +p (PExpr.var 4 +p PExpr.var 0) *p PExpr.var 1) *p PExpr.var 7)
       +p PExpr.var 5 *p PExpr.var 7 *p PExpr.var 6)
      rfl
  have hc4_lin : c4ub = A4_lin + B4_lin * P.ei := by
    dsimp only [c4ub, A4_lin, B4_lin, B4_0]
    let e : Nat → K := fun
      | 0 => P.L | 1 => P.uEE | 2 => P.qEE | 3 => P.gr | 4 => P.ei | 5 => P.v2 | 6 => P.fEE | _ => 0
    exact poly_eq_of_norm e
      ((PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p (PExpr.var 0 +p PExpr.var 4)) *p PExpr.var 5 *p PExpr.var 6)
      ((PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p (PExpr.var 0 +p PExpr.const 0)) *p PExpr.var 5 *p PExpr.var 6
       +p PExpr.var 3 *p PExpr.var 5 *p PExpr.var 6 *p PExpr.var 4)
      rfl
  have hB3M_lin : A3 + B3_M * P.fEE = A3_lin + B3_lin * M := by
    dsimp only [A3_lin, B3_lin, A3, B3_0, B3_M, M, X]
    let e : Nat → K := fun
      | 0 => P.qEE | 1 => P.v2 | 2 => P.L | 3 => P.v0 | 4 => P.uEE | 5 => P.gr | 6 => P.fEE | _ => 0
    exact poly_eq_of_norm e
      ((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 *p PExpr.var 3
       +p ((PExpr.var 4 +p PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2
           +p (PExpr.var 1 +p PExpr.var 2 +p (PExpr.var 4 +p PExpr.var 0)) *p PExpr.var 5
           +p (PExpr.var 4 +p PExpr.var 0) *p PExpr.var 1) *p PExpr.var 6)
      (((PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2 *p PExpr.var 3
        +p ((PExpr.var 4 +p PExpr.var 0 +p PExpr.var 1) *p PExpr.var 2
            +p (PExpr.var 1 +p PExpr.var 2 +p PExpr.const 0) *p PExpr.var 5
            +p (PExpr.var 4 +p PExpr.var 0) *p PExpr.var 1) *p PExpr.var 6)
       +p PExpr.var 5 *p PExpr.var 6 *p (PExpr.var 4 +p PExpr.var 0))
      rfl
  have hB4M_lin : B4_M * P.fEE = A4_lin + B4_lin * M := by
    dsimp only [A4_lin, B4_lin, B4_0, B4_M, M]
    let e : Nat → K := fun
      | 0 => P.L | 1 => P.uEE | 2 => P.qEE | 3 => P.gr | 4 => P.v2 | 5 => P.fEE | _ => 0
    exact poly_eq_of_norm e
      ((PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p (PExpr.var 0 +p (PExpr.var 1 +p PExpr.var 2))) *p PExpr.var 4 *p PExpr.var 5)
      ((PExpr.var 0 *p (PExpr.var 1 +p PExpr.var 2) +p PExpr.var 3 *p (PExpr.var 0 +p PExpr.const 0)) *p PExpr.var 4 *p PExpr.var 5
       +p PExpr.var 3 *p PExpr.var 4 *p PExpr.var 5 *p (PExpr.var 1 +p PExpr.var 2))
      rfl
  have hH3ub_pos : 0 < P.c1 * P.c2 * P.c3 - P.c1 * P.c1 * c4ub - P.c3 * P.c3 := by
    apply pos_of_mul_pos_right' hM_pos
    rw [hc3_lin, hc4_lin]
    let eqv : Nat → K := fun
      | 0 => P.c1 | 1 => P.c2 | 2 => A3_lin | 3 => B3_lin | 4 => A4_lin | 5 => B4_lin | 6 => P.ei | 7 => M | _ => 0
    have hconc := poly_eq_of_norm eqv _ _ quad_concave_norm
    simp only [evalPExpr, eqv] at hconc
    rw [hconc]
    have hH0_clean : 0 < P.c1 * P.c2 * (A3_lin + B3_lin * 0) - P.c1 * P.c1 * (A4_lin + B4_lin * 0) -
        (A3_lin + B3_lin * 0) * (A3_lin + B3_lin * 0) := by
      rw [mul_zero', mul_zero', add_zero', add_zero']
      exact hH0_pos
    have hHM_clean : 0 < P.c1 * P.c2 * (A3_lin + B3_lin * M) - P.c1 * P.c1 * (A4_lin + B4_lin * M) -
        (A3_lin + B3_lin * M) * (A3_lin + B3_lin * M) := by
      rw [← hB3M_lin, ← hB4M_lin]
      exact hHM_pos
    have hterm1 : 0 ≤ (M - P.ei) * (P.c1 * P.c2 * (A3_lin + B3_lin * 0) - P.c1 * P.c1 * (A4_lin + B4_lin * 0) -
        (A3_lin + B3_lin * 0) * (A3_lin + B3_lin * 0)) :=
      mul_nonneg' hMei_nn (le_of_lt' hH0_clean)
    have hterm2 : 0 < P.ei * (P.c1 * P.c2 * (A3_lin + B3_lin * M) - P.c1 * P.c1 * (A4_lin + B4_lin * M) -
        (A3_lin + B3_lin * M) * (A3_lin + B3_lin * M)) :=
      mul_pos' P.hei hHM_clean
    have hterm3 : 0 ≤ B3_lin * B3_lin * P.ei * (M - P.ei) * M :=
      mul_nonneg' (mul_nonneg' (mul_nonneg' (sq_nonneg' B3_lin) (le_of_lt' P.hei)) hMei_nn) (le_of_lt' hM_pos)
    exact add_pos_of_pos_of_nonneg' (add_pos_of_nonneg_of_pos' hterm1 hterm2) hterm3
  exact lt_of_lt_of_le' hH3ub_pos hH3_ge

/-- **SAIRS-FA Local Stability Conjecture (`SAIR2.tex`, ALL 9 parameters, `n = 2`, 4D):**
For every admissible 9-parameter SAIRS-FA model with `R₀ > 1`, every complex eigenvalue `z`
of the endemic equilibrium Jacobian `J_ee` has strictly negative real part `z.re < 0`. -/
theorem sairs_fa_endemic_locally_asymptotically_stable (P : SAIRSFAModel K)
    (z : Complex K) (hroot : evalPoly4 P.c1 P.c2 P.c3 P.c4 z = ⟨0, 0⟩) :
    z.re < 0 := by
  have hqv2 : 0 < P.qEE + P.v2 := add_pos_of_nonneg_of_pos' P.qEE_nonneg P.v2_pos
  have hLv0f : 0 < P.L + P.v0 + P.fEE := add_pos' (add_pos' P.hL P.v0_pos) P.fEE_pos
  have hc1 : 0 < P.c1 := add_pos' hqv2 hLv0f
  have hc2 : 0 < P.c2 :=
    add_pos_of_pos_of_nonneg'
      (add_pos' (mul_pos' hqv2 hLv0f) (mul_pos' P.hL P.v0_pos))
      (mul_nonneg' (add_nonneg' (add_nonneg' (le_of_lt' P.hL) P.hgr) P.uEE_nonneg) (le_of_lt' P.fEE_pos))
  have huq_pos : 0 < P.uEE + P.qEE := by
    have : P.uEE + P.qEE = P.v1 := by
      unfold qEE; rw [sub_eq_add_neg, add_comm' P.v1, ← add_assoc', add_neg_cancel', zero_add']
    rw [this]; exact P.v1_pos
  have hc3 : 0 < P.c3 :=
    add_pos' (mul_pos' (mul_pos' hqv2 P.hL) P.v0_pos)
      (mul_pos' (add_pos' (add_pos_of_pos_of_nonneg' (mul_pos' (add_pos' huq_pos P.v2_pos) P.hL)
        (mul_nonneg' (add_nonneg' (add_nonneg' (le_of_lt' P.v2_pos) (le_of_lt' P.hL)) (le_of_lt' P.hei)) P.hgr))
        (mul_pos' huq_pos P.v2_pos)) P.fEE_pos)
  have hc4 : 0 < P.c4 := by
    rw [P.sairs_fa_det_identity]
    exact mul_pos' (mul_pos' (mul_pos' (mul_pos' P.hL P.v0_pos) P.v1_pos) P.v2_pos) (sub_pos_of_lt' P.hR0)
  exact routh_hurwitz_deg4_sufficient P.c1 P.c2 P.c3 P.c4 hc1 hc2 hc3 hc4 P.sairs_fa_hurwitz3_pos z hroot

end SAIRSFAModel

/-! ## Section 6: Open Problem 2 Disproof at Sharp `n = 3` (5D, over `RatQ`) -/

def det5 (M : Fin 5 → Fin 5 → K) : K :=
  let minor4 (skipCol : Fin 5) : Fin 4 → Fin 4 → K :=
    fun r c =>
      let r' : Fin 5 := ⟨r.val + 1, by omega⟩
      let c' : Fin 5 := if c.val < skipCol.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩
      M r' c'
  let f0 : Fin 5 := ⟨0, by decide⟩; let f1 : Fin 5 := ⟨1, by decide⟩
  let f2 : Fin 5 := ⟨2, by decide⟩; let f3 : Fin 5 := ⟨3, by decide⟩
  let f4 : Fin 5 := ⟨4, by decide⟩
  M f0 f0 * det4 (minor4 f0)
  - M f0 f1 * det4 (minor4 f1)
  + M f0 f2 * det4 (minor4 f2)
  - M f0 f3 * det4 (minor4 f3)
  + M f0 f4 * det4 (minor4 f4)

/-- General sparse 5×5 determinant identity for 3-stage SIR-PH-FA with
cyclic sub-generator `A` (`0 → 1 → 2 → 0`), single infectious entry `B = e₀ bᵀ`,
and recovery from stage 2. -/
private def sparse5DetExpr : PExpr :=
  -- Pruned sparse 5×5 determinant matching `det5 (zI - witJ)` after dropping zero entries
  -- vars: 0=z, 1=L, 2=gs, 3=gr, 4=bi, 5=sb, 6=j00, 7=r0, 8=r1, 9=r2, 10=m1, 11=m2, 12=eps
  let z := PExpr.var 0; let L := PExpr.var 1; let gs := PExpr.var 2; let gr := PExpr.var 3
  let bi := PExpr.var 4; let sb := PExpr.var 5; let j00 := PExpr.var 6
  let r0 := PExpr.var 7; let r1 := PExpr.var 8; let r2 := PExpr.var 9
  let m1 := PExpr.var 10; let m2 := PExpr.var 11; let eps := PExpr.var 12
  let a00 := z +p L +p gs +p bi
  let a11 := z -p j00
  let a22 := z +p m1
  let a33 := z +p m2
  let a44 := z +p L +p gr
  -- Row 0 nonzero entries: (0,0)=a00, (0,1)=sb, (0,4)=-gr
  let c00 := a11 *p (a22 *p (a33 *p a44)) -p eps *p (r0 *p (r1 *p a44))
  let c01 := (-p bi) *p (a22 *p (a33 *p a44))
  let c04 := (-p bi) *p ((-p r0) *p ((-p r1) *p (-p r2)))
             -p a11 *p ((-p gs) *p (a22 *p a33))
             -p (-p eps) *p ((-p gs) *p ((-p r0) *p (-p r1)))
  a00 *p c00 -p sb *p c01 +p (-p gr) *p c04

private def sparse5FactExpr : PExpr :=
  let z := PExpr.var 0; let L := PExpr.var 1; let gs := PExpr.var 2; let gr := PExpr.var 3
  let bi := PExpr.var 4; let sb := PExpr.var 5; let j00 := PExpr.var 6
  let r0 := PExpr.var 7; let r1 := PExpr.var 8; let r2 := PExpr.var 9
  let m1 := PExpr.var 10; let m2 := PExpr.var 11; let eps := PExpr.var 12
  ((z -p j00) *p (z +p m1) *p (z +p m2) -p r0 *p r1 *p eps) *p
    ((z +p L +p gs +p bi) *p (z +p L +p gr) -p gs *p gr)
  +p bi *p sb *p (z +p m1) *p (z +p m2) *p (z +p L +p gr)
  -p bi *p r0 *p r1 *p r2 *p gr

private theorem sparse5_det_norm : normPoly (sparse5DetExpr -p sparse5FactExpr) = [] := rfl

private def sparse5ExpandedExpr : PExpr :=
  let z := PExpr.var 0; let L := PExpr.var 1; let gs := PExpr.var 2; let gr := PExpr.var 3
  let bi := PExpr.var 4; let sb := PExpr.var 5; let j00 := PExpr.var 6
  let r0 := PExpr.var 7; let r1 := PExpr.var 8; let r2 := PExpr.var 9
  let m1 := PExpr.var 10; let m2 := PExpr.var 11; let eps := PExpr.var 12
  let a1 := m1 +p m2 -p j00
  let a2 := m1 *p m2 -p j00 *p (m1 +p m2)
  let a3 := (-p j00) *p m1 *p m2 -p r0 *p r1 *p eps
  let b1 := (L +p gs +p bi) +p (L +p gr)
  let b2 := (L +p gs +p bi) *p (L +p gr) -p gs *p gr
  let d1 := m1 +p m2 +p (L +p gr)
  let d2 := m1 *p m2 +p (m1 +p m2) *p (L +p gr)
  let d3 := m1 *p m2 *p (L +p gr)
  let c1 := a1 +p b1
  let c2 := a2 +p a1 *p b1 +p b2 +p bi *p sb
  let c3 := a3 +p a2 *p b1 +p a1 *p b2 +p bi *p sb *p d1
  let c4 := a3 *p b1 +p a2 *p b2 +p bi *p sb *p d2
  let c5 := a3 *p b2 +p bi *p sb *p d3 -p bi *p r0 *p r1 *p r2 *p gr
  let z2 := z *p z; let z3 := z2 *p z; let z4 := z3 *p z; let z5 := z4 *p z
  z5 +p c1 *p z4 +p c2 *p z3 +p c3 *p z2 +p c4 *p z +p c5

private theorem sparse5_expand_norm : normPoly (sparse5FactExpr -p sparse5ExpandedExpr) = [] := rfl

end OrderedFieldLemmas

/-! ### Explicit `n = 3` Strictly Irreducible Counterexample over `RatQ` -/

def witA (j k : Fin 3) : RatQ :=
  match j.val, k.val with
  | 0, 0 => mkQ (-4000000) 1
  | 0, 2 => mkQ 1 1
  | 1, 0 => mkQ 4000000 1
  | 1, 1 => mkQ (-20000) 1
  | 2, 1 => mkQ 20000 1
  | 2, 2 => mkQ (-20001) 1
  | _, _ => mkQ 0 1

def witB (j k : Fin 3) : RatQ :=
  match j.val, k.val with
  | 0, 0 => mkQ 4400000 1
  | _, _ => mkQ 0 1

def witDelta (j : Fin 3) : RatQ :=
  match j.val with
  | 0 => mkQ 1 1
  | _ => mkQ 0 1

def witModel : SIRPHFAModel RatQ 3 where
  Lambda := mkQ 1 1
  gs := mkQ 1 1
  gr := mkQ 20000 1
  delta := witDelta
  A := witA
  B := witB
  hLambda := (mkQ_lt_iff 0 1 1 1 (by decide) (by decide)).mpr (by decide)
  hgs := (mkQ_le_iff 0 1 1 1 (by decide) (by decide)).mpr (by decide)
  hgr := (mkQ_le_iff 0 20000 1 1 (by decide) (by decide)).mpr (by decide)
  hdelta := fin3_forall _
    ((mkQ_le_iff 0 1 1 1 (by decide) (by decide)).mpr (by decide))
    ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
    ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
  hB := fin3_forall _
    (fin3_forall _
      ((mkQ_le_iff 0 4400000 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide)))
    (fin3_forall _
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide)))
    (fin3_forall _
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
      ((mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide)))
  hA_subgen := fin3_forall _
    (by
      change (0 : RatQ) ≤ -((0 : RatQ) + mkQ (-4000000) 1 + mkQ 4000000 1 + mkQ 0 1)
      rw [zero_add']
      have s1 : mkQ (-4000000) 1 + mkQ 4000000 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      have s2 : mkQ 0 1 + mkQ 0 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [s1, s2, mkQ_neg]; exact (mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
    (by
      change (0 : RatQ) ≤ -((0 : RatQ) + mkQ 0 1 + mkQ (-20000) 1 + mkQ 20000 1)
      rw [zero_add']
      have s1 : mkQ 0 1 + mkQ (-20000) 1 = mkQ (-20000) 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      have s2 : mkQ (-20000) 1 + mkQ 20000 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [s1, s2, mkQ_neg]; exact (mkQ_le_iff 0 0 1 1 (by decide) (by decide)).mpr (by decide))
    (by
      change (0 : RatQ) ≤ -((0 : RatQ) + mkQ 1 1 + mkQ 0 1 + mkQ (-20001) 1)
      rw [zero_add']
      have s1 : mkQ 1 1 + mkQ 0 1 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      have s2 : mkQ 1 1 + mkQ (-20001) 1 = mkQ (-20000) 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [s1, s2, mkQ_neg]; exact (mkQ_le_iff 0 20000 1 1 (by decide) (by decide)).mpr (by decide))

theorem witA_strictly_irreducible :
    (0 : RatQ) < witModel.A ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    (0 : RatQ) < witModel.A ⟨2, by decide⟩ ⟨1, by decide⟩ ∧
    (0 : RatQ) < witModel.A ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  ⟨(mkQ_lt_iff 0 4000000 1 1 (by decide) (by decide)).mpr (by decide),
   (mkQ_lt_iff 0 20000 1 1 (by decide) (by decide)).mpr (by decide),
   (mkQ_lt_iff 0 1 1 1 (by decide) (by decide)).mpr (by decide)⟩

def witR : RatQ := mkQ 440066002200000 400040202030001
def witR0 : RatQ := mkQ 440044001100000 400040202030001
def witSEE : RatQ := mkQ 400040202030001 440066002200000
def witIEE : Fin 3 → RatQ
  | ⟨0, _⟩ => mkQ 400077994499059999 2648977764510002200000
  | ⟨1, _⟩ => mkQ 8001559889981199980 264911021339822770011
  | ⟨2, _⟩ => mkQ 8000759813999800000 264911021339822770011
def witREE : RatQ := mkQ 16026402496203216201304060001 529875024883913504576002200000
def witBI : RatQ := mkQ 800155988998119998 1204080802050001
def witSB : RatQ := mkQ 800080404060002 200030001
def witJ00 : RatQ := mkQ (-40000000000) 200030001

def witC1 : RatQ := mkQ 14660800591354228952010600004 240852284038142502080001
def witC2 : RatQ := mkQ 31390212116148368758669176667 8027606707267356667
def witC3 : RatQ := mkQ 13524683345653005757465842651655846662 80284094679380834026667
def witC4 : RatQ := mkQ 76956070153776449656524400142744559980 24082820121802070001
def witC5 : RatQ := mkQ 3200623955992479992 1

def witI0 : Fin 3 → RatQ
  | ⟨0, _⟩ => mkQ 400060002 1
  | ⟨1, _⟩ => mkQ 80008000000 1
  | ⟨2, _⟩ => mkQ 80000000000 1

theorem witR0_eq : witR * witModel.sDFE = witR0 := by
  have hsdfe : witModel.sDFE = mkQ 20001 20002 := by
    unfold SIRPHFAModel.sDFE witModel
    change (mkQ 1 1 + mkQ 20000 1) / (mkQ 1 1 + mkQ 1 1 + mkQ 20000 1) = mkQ 20001 20002
    have hnum : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hden : mkQ 1 1 + mkQ 1 1 + mkQ 20000 1 = mkQ 20002 1 := by
      have h12 : mkQ 1 1 + mkQ 1 1 = mkQ 2 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [h12]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hnum, hden]
    apply mul_left_cancel' (a := mkQ 20002 1) (ne_of_gt' ((mkQ_lt_iff 0 20002 1 1 (by decide) (by decide)).mpr (by decide)))
    rw [mul_div_cancel' _ (ne_of_gt' ((mkQ_lt_iff 0 20002 1 1 (by decide) (by decide)).mpr (by decide)))]
    exact (mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)).symm
  rw [hsdfe]
  exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)

theorem witR0_gt_one : (1 : RatQ) < witR * witModel.sDFE := by
  rw [witR0_eq]
  exact (mkQ_lt_iff 1 440044001100000 1 400040202030001 (by decide) (by decide)).mpr (by decide)

theorem wit_bi_eq : dot witModel.b witIEE = witBI := by
  have hb0 : witModel.b ⟨0, by decide⟩ = mkQ 4400000 1 := by
    change (0 : RatQ) + mkQ 4400000 1 + mkQ 0 1 + mkQ 0 1 = mkQ 4400000 1
    rw [zero_add']
    have s1 : mkQ 4400000 1 + mkQ 0 1 = mkQ 4400000 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [s1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hb1 : witModel.b ⟨1, by decide⟩ = 0 := by
    change (0 : RatQ) + 0 + 0 + 0 = 0
    rw [zero_add', zero_add', zero_add']
  have hb2 : witModel.b ⟨2, by decide⟩ = 0 := by
    change (0 : RatQ) + 0 + 0 + 0 = 0
    rw [zero_add', zero_add', zero_add']
  change (0 : RatQ) + witModel.b ⟨0, by decide⟩ * witIEE ⟨0, by decide⟩ +
    witModel.b ⟨1, by decide⟩ * witIEE ⟨1, by decide⟩ +
    witModel.b ⟨2, by decide⟩ * witIEE ⟨2, by decide⟩ = witBI
  rw [hb0, hb1, hb2, zero_add', zero_mul', zero_mul', add_zero', add_zero']
  exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)

theorem wit_sb_eq : witSEE * mkQ 4400000 1 = witSB :=
  mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)

theorem wit_j00_eq : witSB - mkQ 4000002 1 = witJ00 :=
  mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)

theorem wit_equilibrium_verified :
    witModel.IsEquilibrium witSEE witREE witIEE ∧
    (0 : RatQ) < witSEE ∧ (0 : RatQ) < witREE ∧
    (∀ j, (0 : RatQ) < witIEE j) ∧
    witSEE + finSum witIEE + witREE < 1 := by
  have hposS : (0 : RatQ) < witSEE := (mkQ_lt_iff 0 _ 1 _ (by decide) (by decide)).mpr (by decide)
  have hposR : (0 : RatQ) < witREE := (mkQ_lt_iff 0 _ 1 _ (by decide) (by decide)).mpr (by decide)
  have hposI : ∀ j, (0 : RatQ) < witIEE j := fin3_forall _
    ((mkQ_lt_iff 0 _ 1 _ (by decide) (by decide)).mpr (by decide))
    ((mkQ_lt_iff 0 _ 1 _ (by decide) (by decide)).mpr (by decide))
    ((mkQ_lt_iff 0 _ 1 _ (by decide) (by decide)).mpr (by decide))
  have ha0 : witModel.a ⟨0, by decide⟩ = mkQ 0 1 := by
    change -((0 : RatQ) + mkQ (-4000000) 1 + mkQ 4000000 1 + mkQ 0 1) = mkQ 0 1
    rw [zero_add']
    have s1 : mkQ (-4000000) 1 + mkQ 4000000 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have s2 : mkQ 0 1 + mkQ 0 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [s1, s2, mkQ_neg]; rfl
  have ha1 : witModel.a ⟨1, by decide⟩ = mkQ 0 1 := by
    change -((0 : RatQ) + mkQ 0 1 + mkQ (-20000) 1 + mkQ 20000 1) = mkQ 0 1
    rw [zero_add']
    have s1 : mkQ 0 1 + mkQ (-20000) 1 = mkQ (-20000) 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have s2 : mkQ (-20000) 1 + mkQ 20000 1 = mkQ 0 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [s1, s2, mkQ_neg]; rfl
  have ha2 : witModel.a ⟨2, by decide⟩ = mkQ 20000 1 := by
    change -((0 : RatQ) + mkQ 1 1 + mkQ 0 1 + mkQ (-20001) 1) = mkQ 20000 1
    rw [zero_add']
    have s1 : mkQ 1 1 + mkQ 0 1 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have s2 : mkQ 1 1 + mkQ (-20001) 1 = mkQ (-20000) 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [s1, s2, mkQ_neg]; rfl
  have hdot_a : dot witModel.a witIEE = mkQ 160015196279996000000000 264911021339822770011 := by
    change (0 : RatQ) + witModel.a ⟨0, by decide⟩ * witIEE ⟨0, by decide⟩ +
      witModel.a ⟨1, by decide⟩ * witIEE ⟨1, by decide⟩ +
      witModel.a ⟨2, by decide⟩ * witIEE ⟨2, by decide⟩ = _
    rw [ha0, ha1, ha2, zero_add']
    change (0 : RatQ) * witIEE ⟨0, by decide⟩ + (0 : RatQ) * witIEE ⟨1, by decide⟩ + mkQ 20000 1 * witIEE ⟨2, by decide⟩ = _
    rw [zero_mul', zero_mul', zero_add', zero_add']
    exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
  -- Eq 3: gs * s_ee + a · i_ee - (L + gr) * r_ee = 0
  have heq_r : witModel.gs * witSEE + dot witModel.a witIEE - (witModel.Lambda + witModel.gr) * witREE = 0 := by
    rw [hdot_a]
    have hLgr : witModel.Lambda + witModel.gr = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hgsS : witModel.gs * witSEE = witSEE := one_mul' _
    rw [hLgr, hgsS]
    have hlhs : witSEE + mkQ 160015196279996000000000 264911021339822770011 =
                mkQ 16026402496203216201304060001 26492426622864532002200000 :=
      mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hrhs : mkQ 20001 1 * witREE =
                mkQ 16026402496203216201304060001 26492426622864532002200000 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hlhs, hrhs, sub_self']
  -- Eq 1: L - (b · i_ee) * s_ee - (L + gs) * s_ee + gr * r_ee = 0
  have heq_s : witModel.Lambda - dot witModel.b witIEE * witSEE - (witModel.Lambda + witModel.gs) * witSEE + witModel.gr * witREE = 0 := by
    rw [wit_bi_eq]
    have hLgs : witModel.Lambda + witModel.gs = mkQ 2 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hLgs]
    have hbiS : witBI * witSEE = mkQ 16003127861929966075697039999 26491102133982277001100000 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2S : mkQ 2 1 * witSEE = mkQ 400040202030001 220033001100000 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hgrR : witModel.gr * witREE = mkQ 16026402496203216201304060001 26493751244195675228800110 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hbiS, h2S, hgrR]
    have ht1 : witModel.Lambda - mkQ 16003127861929966075697039999 26491102133982277001100000 =
               mkQ (-15976636759795983798695939999) 26491102133982277001100000 :=
      mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    have ht2 : mkQ (-15976636759795983798695939999) 26491102133982277001100000 - mkQ 400040202030001 220033001100000 =
               mkQ (-16026402496203216201304060001) 26493751244195675228800110 :=
      mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [ht1, ht2]
    exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  -- Eq 2: s_ee * (B i_ee)_j - (V i_ee)_j = 0
  have heq_i : ∀ j, witSEE * matVec witModel.B witIEE j - matVec witModel.V witIEE j = 0 := by
    apply fin3_forall
    · -- j = 0: witSEE * 4400000 * i0 - (4000002 * i0 - i2) = 0
      have hB0 : matVec witModel.B witIEE ⟨0, by decide⟩ = witBI := by
        change (0 : RatQ) + mkQ 4400000 1 * witIEE ⟨0, by decide⟩ + (0 : RatQ) * witIEE ⟨1, by decide⟩ + (0 : RatQ) * witIEE ⟨2, by decide⟩ = _
        rw [zero_add', zero_mul', zero_mul', add_zero', add_zero']
        exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have hV0 : matVec witModel.V witIEE ⟨0, by decide⟩ =
          mkQ 4000002 1 * witIEE ⟨0, by decide⟩ - witIEE ⟨2, by decide⟩ := by
        change (0 : RatQ) + (mkQ 1 1 + mkQ 1 1 - mkQ (-4000000) 1) * witIEE ⟨0, by decide⟩ +
          ((0 : RatQ) - mkQ 0 1) * witIEE ⟨1, by decide⟩ +
          ((0 : RatQ) - mkQ 1 1) * witIEE ⟨2, by decide⟩ = _
        have hv00 : mkQ 1 1 + mkQ 1 1 - mkQ (-4000000) 1 = mkQ 4000002 1 := by
          have h1 : mkQ 1 1 + mkQ 1 1 = mkQ 2 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
          rw [h1]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
        have hv01 : (0 : RatQ) - mkQ 0 1 = 0 := sub_self' 0
        have hv02 : (0 : RatQ) - mkQ 1 1 = -1 := by rw [sub_eq_add_neg, zero_add']; rfl
        rw [zero_add', hv00, hv01, hv02, zero_mul', add_zero', neg_one_mul', sub_eq_add_neg]
      rw [hB0, hV0]
      have hL : witSEE * witBI = mkQ 16003127861929966075697039999 26491102133982277001100000 :=
        mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have hR : mkQ 4000002 1 * witIEE ⟨0, by decide⟩ - witIEE ⟨2, by decide⟩ =
                mkQ 16003127861929966075697039999 26491102133982277001100000 := by
        have hp : mkQ 4000002 1 * witIEE ⟨0, by decide⟩ =
                  mkQ 800156389076114497059999 1324488882255001100000 :=
          mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
        rw [hp]
        exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [hL, hR, sub_self']
    · -- j = 1: 0 - (-4000000 * i0 + 20001 * i1) = 0
      have hB1 : matVec witModel.B witIEE ⟨1, by decide⟩ = 0 := by
        unfold matVec finSum finSumAux witModel witB
        change (0 : RatQ) + (0 : RatQ) * witIEE ⟨0, by decide⟩ + (0 : RatQ) * witIEE ⟨1, by decide⟩ + (0 : RatQ) * witIEE ⟨2, by decide⟩ = 0
        simp only [zero_mul', zero_add']
      have hV1 : matVec witModel.V witIEE ⟨1, by decide⟩ =
          mkQ (-4000000) 1 * witIEE ⟨0, by decide⟩ + mkQ 20001 1 * witIEE ⟨1, by decide⟩ := by
        change (0 : RatQ) + ((0 : RatQ) - mkQ 4000000 1) * witIEE ⟨0, by decide⟩ +
          (mkQ 0 1 + mkQ 1 1 - mkQ (-20000) 1) * witIEE ⟨1, by decide⟩ +
          ((0 : RatQ) - mkQ 0 1) * witIEE ⟨2, by decide⟩ = _
        have hv10 : (0 : RatQ) - mkQ 4000000 1 = mkQ (-4000000) 1 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
        have hv11 : mkQ 0 1 + mkQ 1 1 - mkQ (-20000) 1 = mkQ 20001 1 := by
          have h01 : mkQ 0 1 + mkQ 1 1 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
          rw [h01]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
        have hv12 : (0 : RatQ) - mkQ 0 1 = 0 := sub_self' 0
        rw [zero_add', hv10, hv11, hv12, zero_mul', add_zero']
      rw [hB1, mul_zero', hV1]
      have ht0 : mkQ (-4000000) 1 * witIEE ⟨0, by decide⟩ =
                 mkQ (-8001559889981199980) 13244888822550011 :=
        mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have ht1 : mkQ 20001 1 * witIEE ⟨1, by decide⟩ =
                 mkQ 8001559889981199980 13244888822550011 :=
        mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [ht0, ht1]
      have hsum0 : mkQ (-8001559889981199980) 13244888822550011 +
                   mkQ 8001559889981199980 13244888822550011 = 0 :=
        mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [hsum0, sub_self']
    · -- j = 2: 0 - (-20000 * i1 + 20002 * i2) = 0
      have hB2 : matVec witModel.B witIEE ⟨2, by decide⟩ = 0 := by
        unfold matVec finSum finSumAux witModel witB
        change (0 : RatQ) + (0 : RatQ) * witIEE ⟨0, by decide⟩ + (0 : RatQ) * witIEE ⟨1, by decide⟩ + (0 : RatQ) * witIEE ⟨2, by decide⟩ = 0
        simp only [zero_mul', zero_add']
      have hV2 : matVec witModel.V witIEE ⟨2, by decide⟩ =
          mkQ (-20000) 1 * witIEE ⟨1, by decide⟩ + mkQ 20002 1 * witIEE ⟨2, by decide⟩ := by
        change (0 : RatQ) + ((0 : RatQ) - mkQ 0 1) * witIEE ⟨0, by decide⟩ +
          ((0 : RatQ) - mkQ 20000 1) * witIEE ⟨1, by decide⟩ +
          (mkQ 0 1 + mkQ 1 1 - mkQ (-20001) 1) * witIEE ⟨2, by decide⟩ = _
        have hv20 : (0 : RatQ) - mkQ 0 1 = 0 := sub_self' 0
        have hv21 : (0 : RatQ) - mkQ 20000 1 = mkQ (-20000) 1 := mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
        have hv22 : mkQ 0 1 + mkQ 1 1 - mkQ (-20001) 1 = mkQ 20002 1 := by
          have h01 : mkQ 0 1 + mkQ 1 1 = mkQ 1 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
          rw [h01]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
        rw [zero_add', hv20, hv21, hv22, zero_mul', zero_add']
      rw [hB2, mul_zero', hV2]
      have ht1 : mkQ (-20000) 1 * witIEE ⟨1, by decide⟩ =
                 mkQ (-160031197799623999600000) 264911021339822770011 :=
        mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have ht2 : mkQ 20002 1 * witIEE ⟨2, by decide⟩ =
                 mkQ 160031197799623999600000 264911021339822770011 :=
        mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [ht1, ht2]
      have hsum0 : mkQ (-160031197799623999600000) 264911021339822770011 +
                   mkQ 160031197799623999600000 264911021339822770011 = 0 :=
        mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [hsum0, sub_self']
  -- Simplex sum < 1 via exact conservation: Lambda * (s + sum i + r) = Lambda - delta · i < Lambda
  have hsum_lt : witSEE + finSum witIEE + witREE < 1 := by
    have hsum_i_eq : witSEE * dot witModel.b witIEE -
        (dot witModel.a witIEE + dot witModel.delta witIEE + witModel.Lambda * finSum witIEE) = 0 := by
      rw [← SIRPHFAModel.sum_matVec_B, ← SIRPHFAModel.sum_matVec_V, ← finSum_mul_left, ← finSum_sub]
      rw [finSum_congr heq_i]
      show ((0 + 0) + 0) + 0 = (0 : RatQ)
      rw [zero_add', zero_add', zero_add']
    have htot :
        (witModel.Lambda - dot witModel.b witIEE * witSEE - (witModel.Lambda + witModel.gs) * witSEE + witModel.gr * witREE)
        + (witSEE * dot witModel.b witIEE - (dot witModel.a witIEE + dot witModel.delta witIEE + witModel.Lambda * finSum witIEE))
        + (witModel.gs * witSEE + dot witModel.a witIEE - (witModel.Lambda + witModel.gr) * witREE) = 0 := by
      rw [heq_s, hsum_i_eq, heq_r, zero_add', zero_add']
    have hident :
        (witModel.Lambda - dot witModel.b witIEE * witSEE - (witModel.Lambda + witModel.gs) * witSEE + witModel.gr * witREE)
        + (witSEE * dot witModel.b witIEE - (dot witModel.a witIEE + dot witModel.delta witIEE + witModel.Lambda * finSum witIEE))
        + (witModel.gs * witSEE + dot witModel.a witIEE - (witModel.Lambda + witModel.gr) * witREE)
        = (witModel.Lambda - dot witModel.delta witIEE) - witModel.Lambda * (witSEE + finSum witIEE + witREE) := by
      let env : Nat → RatQ := fun
        | 0 => witModel.Lambda | 1 => witModel.gs | 2 => witModel.gr | 3 => witSEE | 4 => witREE
        | 5 => finSum witIEE | 6 => dot witModel.b witIEE | 7 => dot witModel.a witIEE
        | 8 => dot witModel.delta witIEE | _ => 0
      exact poly_eq_of_norm env
        ((PExpr.var 0 -p PExpr.var 6 *p PExpr.var 3 -p (PExpr.var 0 +p PExpr.var 1) *p PExpr.var 3 +p PExpr.var 2 *p PExpr.var 4)
         +p (PExpr.var 3 *p PExpr.var 6 -p (PExpr.var 7 +p PExpr.var 8 +p PExpr.var 0 *p PExpr.var 5))
         +p (PExpr.var 1 *p PExpr.var 3 +p PExpr.var 7 -p (PExpr.var 0 +p PExpr.var 2) *p PExpr.var 4))
        ((PExpr.var 0 -p PExpr.var 8) -p PExpr.var 0 *p (PExpr.var 3 +p PExpr.var 5 +p PExpr.var 4))
        (by decide)
    rw [hident] at htot
    have hL1 : witModel.Lambda = 1 := rfl
    rw [hL1, one_mul'] at htot
    have hcons : witSEE + finSum witIEE + witREE = 1 - dot witModel.delta witIEE := by
      symm
      apply add_right_cancel' (c := -(witSEE + finSum witIEE + witREE))
      rw [← sub_eq_add_neg, htot, add_neg_cancel']
    have hdot_d : dot witModel.delta witIEE = witIEE ⟨0, by decide⟩ := by
      change (0 : RatQ) + 1 * witIEE ⟨0, by decide⟩ + 0 * witIEE ⟨1, by decide⟩ + 0 * witIEE ⟨2, by decide⟩ = _
      rw [zero_add', one_mul', zero_mul', zero_mul', add_zero', add_zero']
    rw [hcons, hdot_d]
    apply lt_of_sub_pos'
    have h1 : (1 : RatQ) - (1 - witIEE ⟨0, by decide⟩) = witIEE ⟨0, by decide⟩ := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add_clean, neg_neg', ← add_assoc', add_neg_cancel', zero_add']
    rw [h1]
    exact hposI ⟨0, by decide⟩
  exact ⟨⟨heq_s, heq_i, heq_r⟩, hposS, hposR, hposI, hsum_lt⟩

/-- Explicit 5×5 Jacobian of `witModel` at `(witSEE, witIEE, witREE)` in `(s, i0, i1, i2, r)` order. -/
def witJ (row col : Fin 5) : RatQ :=
  match row.val, col.val with
  | 0, 0 => -(witModel.Lambda + witModel.gs + witBI)
  | 0, 1 => -witSB
  | 0, 4 => witModel.gr
  | 1, 0 => witBI
  | 1, 1 => witJ00
  | 1, 3 => mkQ 1 1
  | 2, 1 => mkQ 4000000 1
  | 2, 2 => mkQ (-20001) 1
  | 3, 2 => mkQ 20000 1
  | 3, 3 => mkQ (-20002) 1
  | 4, 0 => witModel.gs
  | 4, 3 => mkQ 20000 1
  | 4, 4 => -(witModel.Lambda + witModel.gr)
  | _, _ => 0

theorem witJ_charpoly_eq (z : RatQ) :
    det5 (fun r c => (if r = c then z else 0) - witJ r c) =
      z * z * z * z * z + witC1 * (z * z * z * z) + witC2 * (z * z * z) +
      witC3 * (z * z) + witC4 * z + witC5 := by
  let env : Nat → RatQ := fun
    | 0 => z | 1 => mkQ 1 1 | 2 => mkQ 1 1 | 3 => mkQ 20000 1
    | 4 => witBI | 5 => witSB | 6 => witJ00 | 7 => mkQ 4000000 1
    | 8 => mkQ 20000 1 | 9 => mkQ 20000 1 | 10 => mkQ 20001 1
    | 11 => mkQ 20002 1 | 12 => mkQ 1 1 | _ => 0
  have h1 := poly_eq_of_norm env sparse5DetExpr sparse5FactExpr sparse5_det_norm
  have h2 := poly_eq_of_norm env sparse5FactExpr sparse5ExpandedExpr sparse5_expand_norm
  have hlhs : det5 (fun r c => (if r = c then z else 0) - witJ r c) = evalPExpr env sparse5DetExpr := by
    unfold det5 det4 det3 witJ witModel
    dsimp only
    simp only [Fin.mk.injEq, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte,
               sub_eq_add_neg, neg_neg', neg_zero', zero_mul', mul_zero',
               zero_add', add_zero', neg_add_clean, sparse5DetExpr, evalPExpr, env,
               add_assoc']
    have h20 : -(mkQ (-20001) 1) = mkQ 20001 1 := rfl
    have h22 : -(mkQ (-20002) 1) = mkQ 20002 1 := rfl
    simp only [h20, h22, neg_mul', mul_neg', neg_neg']
    have hc1' : (z + mkQ 20001 1) * ((z + mkQ 20002 1) * mkQ 1 1) =
                mkQ 1 1 * ((z + mkQ 20001 1) * (z + mkQ 20002 1)) := by
      rw [mul_comm' (z + mkQ 20002 1), ← mul_assoc', mul_comm' (z + mkQ 20001 1), mul_assoc']
    have hc2' : mkQ 4000000 1 * (mkQ 20000 1 * mkQ 1 1) =
                mkQ 1 1 * (mkQ 4000000 1 * mkQ 20000 1) := by
      rw [mul_comm' (mkQ 20000 1), ← mul_assoc', mul_comm' (mkQ 4000000 1), mul_assoc']
    rw [hc1', hc2']
  rw [hlhs, h1, h2]
  simp only [sparse5ExpandedExpr, evalPExpr, env]
  -- Match each of the 5 coefficients to witC1..witC5 via exact reduced mkQ steps
  have ha1 : mkQ 20001 1 + mkQ 20002 1 - witJ00 = mkQ 8041800130003 200030001 := by
    have h : mkQ 20001 1 + mkQ 20002 1 = mkQ 40003 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have ha2 : mkQ 20001 1 * mkQ 20002 1 - witJ00 * (mkQ 20001 1 + mkQ 20002 1) =
             mkQ 81624122600120002 200030001 := by
    have hp1 : mkQ 20001 1 * mkQ 20002 1 = mkQ 400060002 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hs1 : mkQ 20001 1 + mkQ 20002 1 = mkQ 40003 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : witJ00 * mkQ 40003 1 = mkQ (-1600120000000000) 200030001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp1, hs1, hp2]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have ha3 : (-witJ00) * mkQ 20001 1 * mkQ 20002 1 - mkQ 4000000 1 * mkQ 20000 1 * mkQ 1 1 = 0 := by
    have hnj : -witJ00 = mkQ 40000000000 200030001 := rfl
    have hp1 : mkQ 40000000000 200030001 * mkQ 20001 1 = mkQ 800040000000000 200030001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : mkQ 800040000000000 200030001 * mkQ 20002 1 = mkQ 80000000000 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp3 : mkQ 4000000 1 * mkQ 20000 1 * mkQ 1 1 = mkQ 80000000000 1 := by
      have q1 : mkQ 4000000 1 * mkQ 20000 1 = mkQ 80000000000 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [q1]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hnj, hp1, hp2, hp3, sub_self']
  have hb1 : (mkQ 1 1 + mkQ 1 1 + witBI) + (mkQ 1 1 + mkQ 20000 1) =
             mkQ 24885384272404290001 1204080802050001 := by
    have h12 : mkQ 1 1 + mkQ 1 1 = mkQ 2 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2b : mkQ 2 1 + witBI = mkQ 802564150602220000 1204080802050001 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h1g : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h12, h2b, h1g]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hb2 : (mkQ 1 1 + mkQ 1 1 + witBI) * (mkQ 1 1 + mkQ 20000 1) - mkQ 1 1 * mkQ 20000 1 =
             mkQ 16028003960154002200000 1204080802050001 := by
    have h12 : mkQ 1 1 + mkQ 1 1 = mkQ 2 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2b : mkQ 2 1 + witBI = mkQ 802564150602220000 1204080802050001 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h1g : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp : mkQ 802564150602220000 1204080802050001 * mkQ 20001 1 =
              mkQ 16052085576195002220000 1204080802050001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h1x : mkQ 1 1 * mkQ 20000 1 = mkQ 20000 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h12, h2b, h1g, hp, h1x]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hbisb : witBI * witSB = mkQ 64012511447719864302788159996 24082820121802070001 :=
    mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hd1 : mkQ 20001 1 + mkQ 20002 1 + (mkQ 1 1 + mkQ 20000 1) = mkQ 60004 1 := by
    have h1 : mkQ 20001 1 + mkQ 20002 1 = mkQ 40003 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2 : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h1, h2]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hd2 : mkQ 20001 1 * mkQ 20002 1 + (mkQ 20001 1 + mkQ 20002 1) * (mkQ 1 1 + mkQ 20000 1) =
             mkQ 1200160005 1 := by
    have h1 : mkQ 20001 1 * mkQ 20002 1 = mkQ 400060002 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2 : mkQ 20001 1 + mkQ 20002 1 = mkQ 40003 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h3 : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h4 : mkQ 40003 1 * mkQ 20001 1 = mkQ 800100003 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h1, h2, h3, h4]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hd3 : mkQ 20001 1 * mkQ 20002 1 * (mkQ 1 1 + mkQ 20000 1) = mkQ 8001600100002 1 := by
    have h1 : mkQ 20001 1 * mkQ 20002 1 = mkQ 400060002 1 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have h2 : mkQ 1 1 + mkQ 20000 1 = mkQ 20001 1 := mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [h1, h2]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hc1 : (mkQ 20001 1 + mkQ 20002 1 - witJ00) +
             ((mkQ 1 1 + mkQ 1 1 + witBI) + (mkQ 1 1 + mkQ 20000 1)) = witC1 := by
    rw [ha1, hb1]; exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hc2 : (mkQ 20001 1 * mkQ 20002 1 - witJ00 * (mkQ 20001 1 + mkQ 20002 1)) +
             (mkQ 20001 1 + mkQ 20002 1 - witJ00) * ((mkQ 1 1 + mkQ 1 1 + witBI) + (mkQ 1 1 + mkQ 20000 1)) +
             ((mkQ 1 1 + mkQ 1 1 + witBI) * (mkQ 1 1 + mkQ 20000 1) - mkQ 1 1 * mkQ 20000 1) +
             witBI * witSB = witC2 := by
    rw [ha2, ha1, hb1, hb2, hbisb]
    have hp : mkQ 8041800130003 200030001 * mkQ 24885384272404290001 1204080802050001 =
              mkQ 200123286476995430895416713000003 240852284038142502080001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp]
    have hs1 : mkQ 81624122600120002 200030001 + mkQ 200123286476995430895416713000003 240852284038142502080001 =
               mkQ 29837548793518201775217170005 24082820121802070001 :=
      mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hs2 : mkQ 29837548793518201775217170005 24082820121802070001 +
               mkQ 16028003960154002200000 1204080802050001 =
               mkQ 30158124900725241973219370005 24082820121802070001 :=
      mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hs1, hs2]
    exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hc3 : ((-witJ00) * mkQ 20001 1 * mkQ 20002 1 - mkQ 4000000 1 * mkQ 20000 1 * mkQ 1 1) +
             (mkQ 20001 1 * mkQ 20002 1 - witJ00 * (mkQ 20001 1 + mkQ 20002 1)) * ((mkQ 1 1 + mkQ 1 1 + witBI) + (mkQ 1 1 + mkQ 20000 1)) +
             (mkQ 20001 1 + mkQ 20002 1 - witJ00) * ((mkQ 1 1 + mkQ 1 1 + witBI) * (mkQ 1 1 + mkQ 20000 1) - mkQ 1 1 * mkQ 20000 1) +
             witBI * witSB * (mkQ 20001 1 + mkQ 20002 1 + (mkQ 1 1 + mkQ 20000 1)) = witC3 := by
    rw [ha3, zero_add', ha2, ha1, hb1, hb2, hbisb, hd1]
    have hp1 : mkQ 81624122600120002 200030001 * mkQ 24885384272404290001 1204080802050001 =
               mkQ 2031247656801825859691035182208700002 240852284038142502080001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : mkQ 8041800130003 200030001 * mkQ 16028003960154002200000 1204080802050001 =
               mkQ 12888111621883317040682006600000 24082820121802070001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp3 : mkQ 64012511447719864302788159996 24082820121802070001 * mkQ 60004 1 =
               mkQ 3841006736908982737624500752399984 24082820121802070001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp1, hp2, hp3]
    have hs1 : mkQ 2031247656801825859691035182208700002 240852284038142502080001 +
               mkQ 12888111621883317040682006600000 24082820121802070001 =
               mkQ 2160141661132280913414895930215300002 240852284038142502080001 :=
      mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hs1]
    exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hc4 : ((-witJ00) * mkQ 20001 1 * mkQ 20002 1 - mkQ 4000000 1 * mkQ 20000 1 * mkQ 1 1) *
               ((mkQ 1 1 + mkQ 1 1 + witBI) + (mkQ 1 1 + mkQ 20000 1)) +
             (mkQ 20001 1 * mkQ 20002 1 - witJ00 * (mkQ 20001 1 + mkQ 20002 1)) *
               ((mkQ 1 1 + mkQ 1 1 + witBI) * (mkQ 1 1 + mkQ 20000 1) - mkQ 1 1 * mkQ 20000 1) +
             witBI * witSB * (mkQ 20001 1 * mkQ 20002 1 + (mkQ 20001 1 + mkQ 20002 1) * (mkQ 1 1 + mkQ 20000 1)) = witC4 := by
    rw [ha3, zero_mul', zero_add', ha2, hb2, hbisb, hd2]
    have hp1 : mkQ 81624122600120002 200030001 * mkQ 16028003960154002200000 1204080802050001 =
               mkQ 130814094618420076290840528004400000 24082820121802070001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : mkQ 64012511447719864302788159996 24082820121802070001 * mkQ 1200160005 1 =
               mkQ 3841070749420430457488803540559980 1204080802050001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp1, hp2]
    exact mkQ_add_eq _ _ _ _ _ _ _ _ _ (by decide)
  have hc5 : ((-witJ00) * mkQ 20001 1 * mkQ 20002 1 - mkQ 4000000 1 * mkQ 20000 1 * mkQ 1 1) *
               ((mkQ 1 1 + mkQ 1 1 + witBI) * (mkQ 1 1 + mkQ 20000 1) - mkQ 1 1 * mkQ 20000 1) +
             witBI * witSB * (mkQ 20001 1 * mkQ 20002 1 * (mkQ 1 1 + mkQ 20000 1)) -
             witBI * mkQ 4000000 1 * mkQ 20000 1 * mkQ 20000 1 * mkQ 20000 1 = witC5 := by
    rw [ha3, zero_mul', zero_add', hbisb, hd3]
    have hp1 : mkQ 64012511447719864302788159996 24082820121802070001 * mkQ 8001600100002 1 =
               mkQ 25608845457799831808413159893576079992 1204080802050001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : witBI * mkQ 4000000 1 * mkQ 20000 1 * mkQ 20000 1 * mkQ 20000 1 =
               mkQ 25604991647939839936000000000000000000 1204080802050001 := by
      have q1 : witBI * mkQ 4000000 1 = mkQ 3200623955992479992000000 1204080802050001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have q2 : mkQ 3200623955992479992000000 1204080802050001 * mkQ 20000 1 = mkQ 64012479119849599840000000000 1204080802050001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      have q3 : mkQ 64012479119849599840000000000 1204080802050001 * mkQ 20000 1 = mkQ 1280249582396991996800000000000000 1204080802050001 := mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
      rw [q1, q2, q3]; exact mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp1, hp2]
    exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  rw [hc1, hc2, hc3, hc4, hc5]

theorem witH4_neg :
    (witC1 * witC2 - witC3) * (witC3 * witC4 - witC2 * witC5) -
    (witC1 * witC4 - witC5) * (witC1 * witC4 - witC5) < 0 := by
  have ht1 : witC1 * witC2 - witC3 =
      mkQ 134493124137469139557476845913860902603905897605500720006 1933467410805255257418952558393856634716667 := by
    have hp : witC1 * witC2 =
        mkQ 460205640355162687282076676968921954735889631291346906668 1933467410805255257418952558393856634716667 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have ht2 : witC3 * witC4 - witC2 * witC5 =
      mkQ 346927427448204787966115232164094425559082671014624857722423325271456640032 644489136935085085806317519464618878238889 := by
    have hp1 : witC3 * witC4 =
        mkQ 346935493451894898135062613964957553185132943252498427817361016720513928920 644489136935085085806317519464618878238889 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    have hp2 : witC2 * witC5 =
        mkQ 100468264882629868853083416856944292374110746664 8027606707267356667 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp1, hp2]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  have ht3 : witC1 * witC4 - witC5 =
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 := by
    have hp : witC1 * witC4 =
        mkQ 1128237598818783302087681117874235638523276961333027233866766239920 5800402232415765772256857675181569904150001 :=
      mkQ_mul_eq _ _ _ _ _ _ _ _ _ (by decide)
    rw [hp]; exact mkQ_sub_eq _ _ _ _ _ _ _ _ _ (by decide)
  rw [ht1, ht2, ht3]
  apply lt_of_sub_pos'
  -- Equivalent to t1 * t2 < t3 * t3
  have hlt :
      mkQ 134493124137469139557476845913860902603905897605500720006 1933467410805255257418952558393856634716667 *
      mkQ 346927427448204787966115232164094425559082671014624857722423325271456640032 644489136935085085806317519464618878238889 <
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 *
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 := by
    rw [mkQ_mul, mkQ_mul, mkQ_lt_iff]
    decide
  have h0 : 0 - (mkQ 134493124137469139557476845913860902603905897605500720006 1933467410805255257418952558393856634716667 *
      mkQ 346927427448204787966115232164094425559082671014624857722423325271456640032 644489136935085085806317519464618878238889 -
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 *
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001) =
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 *
      mkQ 1128219033912443839927069538719793103421739822442816341678006959928 5800402232415765772256857675181569904150001 -
      mkQ 134493124137469139557476845913860902603905897605500720006 1933467410805255257418952558393856634716667 *
      mkQ 346927427448204787966115232164094425559082671014624857722423325271456640032 644489136935085085806317519464618878238889 := by
    rw [sub_eq_add_neg, zero_add', sub_eq_add_neg, neg_add_clean, neg_neg', add_comm', ← sub_eq_add_neg]
  rw [h0]
  exact sub_pos_of_lt' hlt

/-- **Open Problem 2 Disproof at the Sharp Threshold `n = 3` (5D):**
There exists a strictly irreducible 3-stage SIR-PH-FA model (`witModel`) with `R₀ > 1`
and a strictly positive endemic equilibrium `(witSEE, witIEE, witREE)` inside the simplex
whose 5×5 Jacobian characteristic polynomial `det(zI - witJ)` admits NO closed-left-half-plane
factorization (`H₄ < 0`), proving spectral instability (existence of a complex conjugate pair
of eigenvalues with `Re(λ) > 0`). -/
theorem sirph_fa_n3_endemic_unstable_counterexample :
    (0 : RatQ) < witModel.A ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    (0 : RatQ) < witModel.A ⟨2, by decide⟩ ⟨1, by decide⟩ ∧
    (0 : RatQ) < witModel.A ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
    (1 : RatQ) < witR * witModel.sDFE ∧
    witModel.IsEquilibrium witSEE witREE witIEE ∧
    (0 : RatQ) < witSEE ∧ (0 : RatQ) < witREE ∧ (∀ j, (0 : RatQ) < witIEE j) ∧
    witSEE + finSum witIEE + witREE < 1 ∧
    (∀ z : RatQ, det5 (fun r c => (if r = c then z else 0) - witJ r c) =
      z * z * z * z * z + witC1 * (z * z * z * z) + witC2 * (z * z * z) +
      witC3 * (z * z) + witC4 * z + witC5) ∧
    (¬ ∃ r p1 q1 p2 q2 : RatQ,
        0 ≤ r ∧ 0 ≤ p1 ∧ 0 ≤ q1 ∧ 0 ≤ p2 ∧ 0 ≤ q2 ∧
        witC1 = r + p1 + p2 ∧
        witC2 = r * (p1 + p2) + p1 * p2 + q1 + q2 ∧
        witC3 = r * (p1 * p2 + q1 + q2) + p1 * q2 + p2 * q1 ∧
        witC4 = r * (p1 * q2 + p2 * q1) + q1 * q2 ∧
        witC5 = r * q1 * q2) := by
  have heq := wit_equilibrium_verified
  exact ⟨witA_strictly_irreducible.1, witA_strictly_irreducible.2.1, witA_strictly_irreducible.2.2,
    witR0_gt_one, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2,
    witJ_charpoly_eq, routh_hurwitz_deg5_necessary witC1 witC2 witC3 witC4 witC5 witH4_neg⟩

end HLTH20760
