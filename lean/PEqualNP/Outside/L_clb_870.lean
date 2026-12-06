import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_870

open Finset

/-- The sign of inner product modulo two: -1 to the number of common true positions. -/
def ipSign (n : ℕ) (x y : Fin n → Bool) : ℤ :=
  (-1) ^ (univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card

theorem ipSign_eq_prod (n : ℕ) (x y : Fin n → Bool) :
    ipSign n x y = ∏ i : Fin n, (if x i = true ∧ y i = true then (-1 : ℤ) else 1) := by
  unfold ipSign
  rw [Finset.prod_ite]
  simp

theorem ipSign_sq (n : ℕ) (x y : Fin n → Bool) : ipSign n x y * ipSign n x y = 1 := by
  unfold ipSign
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem ipSign_orth (n : ℕ) (y y' : Fin n → Bool) :
    ∑ x : Fin n → Bool, ipSign n x y * ipSign n x y' = if y = y' then (2 : ℤ) ^ n else 0 := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x y * ipSign n x y' =
      ∏ i : Fin n, ((if x i = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if x i = true ∧ y' i = true then (-1 : ℤ) else 1)) := by
    intro x
    rw [ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun (i : Fin n) (b : Bool) => (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  have h3 : ∀ i : Fin n, (∑ b : Bool, (if b = true ∧ y i = true then (-1 : ℤ) else 1) *
        (if b = true ∧ y' i = true then (-1 : ℤ) else 1)) = if y i = y' i then 2 else 0 := by
    intro i
    cases y i <;> cases y' i <;> simp
  simp_rw [h3]
  rw [Finset.prod_ite_zero]
  by_cases h : y = y'
  · subst h; simp
  · have : ¬ ∀ i ∈ (univ : Finset (Fin n)), y i = y' i :=
      fun hh => h (funext fun i => hh i (mem_univ i))
    rw [if_neg this, if_neg h]

/-- Lindsey's lemma. -/
theorem lindsey (n : ℕ) (A B : Finset (Fin n → Bool)) :
    (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤ (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by
  have h1 : (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2 ≤
      (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 ≤
      ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
  have h3 : ∑ x : Fin n → Bool, (∑ y ∈ B, ipSign n x y) ^ 2 = (B.card : ℤ) * 2 ^ n := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have : ∀ y ∈ B, ∑ x : Fin n → Bool, ∑ y' ∈ B, ipSign n x y * ipSign n x y' = 2 ^ n := by
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [ipSign_orth]
      simp [hy]
    rw [Finset.sum_congr rfl this]
    simp
  calc (∑ x ∈ A, ∑ y ∈ B, ipSign n x y) ^ 2
      ≤ (A.card : ℤ) * ∑ x ∈ A, (∑ y ∈ B, ipSign n x y) ^ 2 := h1
    _ ≤ (A.card : ℤ) * ((B.card : ℤ) * 2 ^ n) := by
        apply mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = (A.card : ℤ) * (B.card : ℤ) * 2 ^ n := by ring

/-- The total sum of the inner product sign matrix is 2 ^ n. -/
theorem ipSign_total (n : ℕ) :
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ipSign n x y = (2 : ℤ) ^ n := by
  have h1 : ∀ x : Fin n → Bool, ipSign n x (fun _ => false) = 1 := by
    intro x
    simp [ipSign]
  rw [Finset.sum_comm]
  have h2 : ∀ y : Fin n → Bool, ∑ x : Fin n → Bool, ipSign n x y =
      if y = (fun _ => false) then (2 : ℤ) ^ n else 0 := by
    intro y
    rw [← ipSign_orth n y (fun _ => false)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h1, mul_one]
  simp_rw [h2]
  simp

/-- The sign is plus or minus one. -/
theorem ipSign_cases (n : ℕ) (x y : Fin n → Bool) : ipSign n x y = 1 ∨ ipSign n x y = -1 := by
  unfold ipSign
  exact neg_one_pow_eq_or ℤ _

theorem ipSign_of_odd (n : ℕ) (x y : Fin n → Bool)
    (h : Odd (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card) :
    ipSign n x y = -1 := by
  unfold ipSign
  exact Odd.neg_one_pow h

theorem ipSign_of_not_odd (n : ℕ) (x y : Fin n → Bool)
    (h : ¬ Odd (Finset.univ.filter (fun i : Fin n => x i = true ∧ y i = true)).card) :
    ipSign n x y = 1 := by
  unfold ipSign
  exact Even.neg_one_pow (Nat.not_odd_iff_even.mp h)

/-- Coordinatewise exclusive or. -/
def bx {n : ℕ} (x a : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (a i)

theorem bx_injective {n : ℕ} (c : Fin n → Bool) :
    Function.Injective (fun x : Fin n → Bool => bx x c) := by
  intro x x' hxx
  funext i
  have h := congrFun hxx i
  simp only [bx] at h
  revert h
  cases x i <;> cases x' i <;> cases c i <;> simp

theorem ipSign_bx_left (n : ℕ) (x a y : Fin n → Bool) :
    ipSign n (bx x a) y = ipSign n x y * ipSign n a y := by
  rw [ipSign_eq_prod, ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (a i) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;> simp [bx, hx, ha, hy]

theorem ipSign_bx_right (n : ℕ) (x y b : Fin n → Bool) :
    ipSign n x (bx y b) = ipSign n x y * ipSign n x b := by
  rw [ipSign_eq_prod, ipSign_eq_prod, ipSign_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Bool.eq_false_or_eq_true (x i) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (y i) with hy | hy <;>
    rcases Bool.eq_false_or_eq_true (b i) with hb | hb <;> simp [bx, hx, hy, hb]

/-- A rectangle on which the inner product is always odd is small. -/
theorem rect_small (m : ℕ) (A B : Finset (Fin m → Bool))
    (h : ∀ x ∈ A, ∀ y ∈ B, ipSign m x y = -1) : 2 * A.card * B.card ≤ 2 ^ m := by
  classical
  rcases A.eq_empty_or_nonempty with hA | ⟨a0, ha0⟩
  · subst hA; simp
  rcases B.eq_empty_or_nonempty with hB | ⟨b0, hb0⟩
  · subst hB; simp
  have hdisj : Disjoint A (A.image (fun x => bx x a0)) := by
    rw [Finset.disjoint_left]
    intro a' ha' hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, rfl⟩ := hmem
    have h1 := h _ ha' b0 hb0
    rw [ipSign_bx_left, h a ha b0 hb0, h a0 ha0 b0 hb0] at h1
    norm_num at h1
  have hcardA : (A ∪ A.image (fun x => bx x a0)).card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (bx_injective a0)]
    ring
  have hcardB : (B.image (fun y => bx y b0)).card = B.card :=
    Finset.card_image_of_injective _ (bx_injective b0)
  have hone : ∀ x ∈ A ∪ A.image (fun x => bx x a0), ∀ y ∈ B.image (fun y => bx y b0),
      ipSign m x y = 1 := by
    intro x hx y hy
    rw [Finset.mem_image] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    have key : ∀ a ∈ A, ipSign m a (bx y b0) = 1 := by
      intro a ha
      rw [ipSign_bx_right, h a ha y hy, h a ha b0 hb0]
      norm_num
    rcases Finset.mem_union.mp hx with hx | hx
    · exact key x hx
    · rw [Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      rw [ipSign_bx_left, key a ha, key a0 ha0]
      norm_num
  have hsum : ∑ x ∈ A ∪ A.image (fun x => bx x a0), ∑ y ∈ B.image (fun y => bx y b0),
      ipSign m x y = (2 * (A.card : ℤ)) * (B.card : ℤ) := by
    have h1 : ∑ x ∈ A ∪ A.image (fun x => bx x a0), ∑ y ∈ B.image (fun y => bx y b0),
        ipSign m x y = ∑ x ∈ A ∪ A.image (fun x => bx x a0),
          ∑ y ∈ B.image (fun y => bx y b0), (1 : ℤ) :=
      Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hone x hx y hy))
    rw [h1]
    simp only [Finset.sum_const, hcardA, hcardB, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hl := lindsey m (A ∪ A.image (fun x => bx x a0)) (B.image (fun y => bx y b0))
  rw [hsum, hcardA, hcardB] at hl
  push_cast at hl
  have hApos : 0 < A.card := Finset.card_pos.mpr ⟨a0, ha0⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨b0, hb0⟩
  have hpos : 0 < 2 * A.card * B.card := by positivity
  have hl2 : (2 * A.card * B.card) * (2 * A.card * B.card) ≤ (2 * A.card * B.card) * 2 ^ m := by
    zify
    nlinarith [hl]
  exact Nat.le_of_mul_le_mul_left hl2 hpos

/-- Covering the odd pairs by odd rectangles needs many rectangles. -/
theorem cover_bound (m : ℕ) {ι : Type} (T : Finset ι) (A B : ι → Finset (Fin m → Bool))
    (hodd : ∀ S ∈ T, ∀ x ∈ A S, ∀ y ∈ B S, ipSign m x y = -1)
    (hcov : ∀ x y, ipSign m x y = -1 → ∃ S ∈ T, x ∈ A S ∧ y ∈ B S) :
    2 ^ m ≤ T.card + 1 := by
  classical
  have h1 : ∀ p : (Fin m → Bool) × (Fin m → Bool),
      ipSign m p.1 p.2 = 1 - 2 * (if ipSign m p.1 p.2 = -1 then (1 : ℤ) else 0) := by
    intro p
    rcases ipSign_cases m p.1 p.2 with h | h <;> rw [h] <;> norm_num
  have h2 : ∑ p : (Fin m → Bool) × (Fin m → Bool), ipSign m p.1 p.2 = (2 : ℤ) ^ m := by
    rw [Fintype.sum_prod_type]
    exact ipSign_total m
  have h3 : ∑ p : (Fin m → Bool) × (Fin m → Bool), ipSign m p.1 p.2 =
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
        (1 - 2 * (if ipSign m p.1 p.2 = -1 then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl (fun p _ => h1 p)
  have hc : Fintype.card ((Fin m → Bool) × (Fin m → Bool)) = 2 ^ m * 2 ^ m := by
    simp
  rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at h2
  simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_one] at h2
  push_cast at h2
  have hsub : (Finset.univ.filter
      (fun p : (Fin m → Bool) × (Fin m → Bool) => ipSign m p.1 p.2 = -1)) ⊆
      T.biUnion (fun S => A S ×ˢ B S) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨S, hS, hx, hy⟩ := hcov p.1 p.2 hp.2
    rw [Finset.mem_biUnion]
    exact ⟨S, hS, Finset.mem_product.mpr ⟨hx, hy⟩⟩
  have hle : (Finset.univ.filter
      (fun p : (Fin m → Bool) × (Fin m → Bool) => ipSign m p.1 p.2 = -1)).card ≤
      ∑ S ∈ T, (A S).card * (B S).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Finset.card_product]
  have hrect : ∑ S ∈ T, 2 * ((A S).card * (B S).card) ≤ T.card * 2 ^ m := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun S hS => ?_
    have := rect_small m (A S) (B S) (hodd S hS)
    linarith
  rw [← Finset.mul_sum] at hrect
  have hfin : 2 ^ m * 2 ^ m ≤ (T.card + 1) * 2 ^ m := by
    zify at hle hrect ⊢
    nlinarith [h2, hle, hrect]
  exact Nat.le_of_mul_le_mul_right hfin (by positivity)

theorem final : ∀ (m n k : ℕ) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
  (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
    (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
  (∀ (x y : Fin m → Bool),
    ((∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card)) →
  2 ^ m ≤ n.choose k + 1 := by
  intro m n k e hside hmain
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Prop, ∀ p, D p ↔
      ∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false :=
    ⟨fun p => ∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false,
      fun p => Iff.rfl⟩
  have hD1 : ∀ p, D p → ∀ (x x' y : Fin m → Bool),
      (e x y).getD p false = (e x' y).getD p false := fun p hp => (hD p).mp hp
  have hD2 : ∀ p, ¬ D p → ∀ (x y y' : Fin m → Bool),
      (e x y).getD p false = (e x y').getD p false :=
    fun p hp => (hside p).resolve_left (fun hh => hp ((hD p).mpr hh))
  obtain ⟨A, hA⟩ : ∃ A : Finset (Fin n) → Finset (Fin m → Bool), ∀ S x, x ∈ A S ↔
      ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → ¬ D ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) →
        (e x (fun _ => false)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
    ⟨fun S => Finset.univ.filter (fun x => ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        ¬ D ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) →
        (e x (fun _ => false)).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true),
      fun S x => by simp⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n) → Finset (Fin m → Bool), ∀ S y, y ∈ B S ↔
      ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) → D ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) →
        (e (fun _ => false) y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true :=
    ⟨fun S => Finset.univ.filter (fun y => ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        D ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) →
        (e (fun _ => false) y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true),
      fun S y => by simp⟩
  have key : ∀ (S : Finset (Fin n)) (x y : Fin m → Bool), (x ∈ A S ∧ y ∈ B S) ↔
      ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
    intro S x y
    rw [hA, hB]
    constructor
    · rintro ⟨hx, hy⟩ i hi j hj hij
      by_cases hd : D ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ))
      · rw [hD1 _ hd x (fun _ => false) y]
        exact hy i hi j hj hij hd
      · rw [hD2 _ hd x y (fun _ => false)]
        exact hx i hi j hj hij hd
    · intro hall
      constructor
      · intro i hi j hj hij hd
        rw [← hD2 _ hd x y (fun _ => false)]
        exact hall i hi j hj hij
      · intro i hi j hj hij hd
        rw [← hD1 _ hd x (fun _ => false) y]
        exact hall i hi j hj hij
  have hfin := cover_bound m (Finset.powersetCard k (Finset.univ : Finset (Fin n))) A B
    (by
      intro S hS x hx y hy
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      exact ipSign_of_odd m x y ((hmain x y).mp ⟨S, hcard, (key S x y).mp ⟨hx, hy⟩⟩))
    (by
      intro x y hxy
      have hodd : Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card := by
        by_contra hno
        rw [ipSign_of_not_odd m x y hno] at hxy
        norm_num at hxy
      obtain ⟨S, hcard, hall⟩ := (hmain x y).mpr hodd
      exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩,
        (key S x y).mpr hall⟩)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hfin
  exact hfin

end PEqualNP.Outside.L_clb_870

theorem PEqualNP.Outside.L_clb_870 : ∀ (m n k : ℕ) (e : (Fin m → Bool) → (Fin m → Bool) → List Bool),
  (∀ p : ℕ, (∀ (x x' y : Fin m → Bool), (e x y).getD p false = (e x' y).getD p false) ∨
    (∀ (x y y' : Fin m → Bool), (e x y).getD p false = (e x y').getD p false)) →
  (∀ (x y : Fin m → Bool),
    ((∃ S : Finset (Fin n), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
        (e x y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ↔
      Odd (Finset.univ.filter (fun i : Fin m => x i = true ∧ y i = true)).card)) →
  2 ^ m ≤ n.choose k + 1 := by
  exact PEqualNP.Outside.L_clb_870.final
