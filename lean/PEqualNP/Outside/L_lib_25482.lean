import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25482

def st (m x y : ℕ) : ℤ := if y % m = (x + 1) % m then 1 else -1

theorem st_unit (m x y : ℕ) : st m x y = 1 ∨ st m x y = -1 := by
  unfold st; split <;> simp

theorem st_mod3 (x y : ℕ) (h : ℤ) (hx : x < 3) (hy : y < 3) (hxy : x ≠ y) (hh : h % 3 = (x : ℤ)) :
    (h + st 3 x y) % 3 = (y : ℤ) := by
  unfold st; split_ifs <;> omega

theorem st_mod4 (x y : ℕ) (h : ℤ) (hx : x < 4) (hy : y < 4) (hxy : (x + y) % 2 = 1)
    (hh : h % 4 = (x : ℤ)) : (h + st 4 x y) % 4 = (y : ℤ) := by
  unfold st; split_ifs <;> omega

def hrow (col : ℕ → ℕ → Fin 3) : ℕ → ℤ
  | 0 => ((col 0 0).val : ℤ)
  | j + 1 => hrow col j + st 3 (col 0 j).val (col 0 (j + 1)).val

def hgt (col : ℕ → ℕ → Fin 3) : ℕ → ℕ → ℤ
  | 0, j => hrow col j
  | i + 1, j => hgt col i j + st 3 (col i j).val (col (i + 1) j).val

section fwd
variable (R C : ℕ) (col : ℕ → ℕ → Fin 3)
  (hH : ∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1))
  (hV : ∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j)
include hH hV

theorem hgt_mod : ∀ i j, i < R → j < C → hgt col i j % 3 = ((col i j).val : ℤ) := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      intro _ _
      show (((col 0 0).val : ℤ)) % 3 = ((col 0 0).val : ℤ)
      have := (col 0 0).isLt
      omega
    | succ j ih =>
      intro hR hC
      show (hrow col j + st 3 (col 0 j).val (col 0 (j + 1)).val) % 3 = ((col 0 (j + 1)).val : ℤ)
      exact st_mod3 _ _ _ (col 0 j).isLt (col 0 (j + 1)).isLt (fun e => hH 0 j hR hC (Fin.ext e))
        (ih hR (by omega))
  | succ i ih =>
    intro j hR hC
    show (hgt col i j + st 3 (col i j).val (col (i + 1) j).val) % 3 = ((col (i + 1) j).val : ℤ)
    exact st_mod3 _ _ _ (col i j).isLt (col (i + 1) j).isLt (fun e => hV i j hR hC (Fin.ext e))
      (ih j (by omega) hC)

theorem hgt_row : ∀ i j, i < R → j + 1 < C →
    (hgt col i (j + 1) - hgt col i j = 1 ∨ hgt col i (j + 1) - hgt col i j = -1) := by
  intro i
  induction i with
  | zero =>
    intro j _ _
    have s := st_unit 3 (col 0 j).val (col 0 (j + 1)).val
    have e : hgt col 0 (j + 1) = hgt col 0 j + st 3 (col 0 j).val (col 0 (j + 1)).val := rfl
    omega
  | succ i ih =>
    intro j hR hC
    have h1 := ih j (by omega) hC
    have s1 := st_unit 3 (col i j).val (col (i + 1) j).val
    have s2 := st_unit 3 (col i (j + 1)).val (col (i + 1) (j + 1)).val
    have m1 := hgt_mod R C col hH hV (i + 1) j hR (by omega)
    have m2 := hgt_mod R C col hH hV (i + 1) (j + 1) hR hC
    have ne : (col (i + 1) j).val ≠ (col (i + 1) (j + 1)).val := fun e => hH (i + 1) j hR hC (Fin.ext e)
    have l1 := (col (i + 1) j).isLt
    have l2 := (col (i + 1) (j + 1)).isLt
    have e1 : hgt col (i + 1) j = hgt col i j + st 3 (col i j).val (col (i + 1) j).val := rfl
    have e2 : hgt col (i + 1) (j + 1) =
        hgt col i (j + 1) + st 3 (col i (j + 1)).val (col (i + 1) (j + 1)).val := rfl
    omega

theorem forward (d : ℕ → ℕ → Fin 3)
    (hD : ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧ (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)) :
    ∃ g : ℕ → ℕ → Bool, ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      (d i j = 0 → ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j)) ∧
      (d i j = 1 → g i j = g (i + 1) (j + 1) ∧ g i (j + 1) ≠ g (i + 1) j) ∧
      (d i j = 2 → g i (j + 1) = g (i + 1) j ∧ g i j ≠ g (i + 1) (j + 1)) := by
  refine ⟨fun i j => decide ((hgt col i j / 2 + (i : ℤ)) % 2 = 1), ?_⟩
  intro i j hR hC
  have r1 := hgt_row R C col hH hV i j (by omega) hC
  have r2 := hgt_row R C col hH hV (i + 1) j hR hC
  have v1 := st_unit 3 (col i j).val (col (i + 1) j).val
  have v2 := st_unit 3 (col i (j + 1)).val (col (i + 1) (j + 1)).val
  have e1 : hgt col (i + 1) j = hgt col i j + st 3 (col i j).val (col (i + 1) j).val := rfl
  have e2 : hgt col (i + 1) (j + 1) =
      hgt col i (j + 1) + st 3 (col i (j + 1)).val (col (i + 1) (j + 1)).val := rfl
  have ma := hgt_mod R C col hH hV i j (by omega) (by omega)
  have mb := hgt_mod R C col hH hV i (j + 1) (by omega) hC
  have mc := hgt_mod R C col hH hV (i + 1) j hR (by omega)
  have me := hgt_mod R C col hH hV (i + 1) (j + 1) hR hC
  simp only [decide_eq_decide, ne_eq, Nat.cast_add, Nat.cast_one]
  refine ⟨fun _ => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · omega
  · have ne : (col i j).val ≠ (col (i + 1) (j + 1)).val := fun e => (hD i j hR hC).1 h1 (Fin.ext e)
    omega
  · have ne : (col i (j + 1)).val ≠ (col (i + 1) j).val := fun e => (hD i j hR hC).2 h2 (Fin.ext e)
    omega

end fwd

def kk (g : ℕ → ℕ → Bool) (i j : ℕ) : ℕ :=
  2 * (((if g i j = true then 1 else 0) + i) % 2) + (i + j) % 2

theorem kk_lt (g : ℕ → ℕ → Bool) (i j : ℕ) : kk g i j < 4 := by unfold kk; omega

theorem kk_par (g : ℕ → ℕ → Bool) (i j : ℕ) : kk g i j % 2 = (i + j) % 2 := by unfold kk; omega

theorem kk_g (g : ℕ → ℕ → Bool) (i j : ℕ) : g i j = true ↔ (kk g i j / 2 + i) % 2 = 1 := by
  unfold kk
  cases g i j
  · simp only [Bool.false_eq_true, if_false, false_iff]; omega
  · simp only [if_true, true_iff]; omega

def lrow (g : ℕ → ℕ → Bool) : ℕ → ℤ
  | 0 => ((kk g 0 0 : ℕ) : ℤ)
  | j + 1 => lrow g j + st 4 (kk g 0 j) (kk g 0 (j + 1))

def lft (g : ℕ → ℕ → Bool) : ℕ → ℕ → ℤ
  | 0, j => lrow g j
  | i + 1, j => lft g i j + st 4 (kk g i j) (kk g (i + 1) j)

theorem lft_mod (g : ℕ → ℕ → Bool) : ∀ i j, lft g i j % 4 = ((kk g i j : ℕ) : ℤ) := by
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      show ((kk g 0 0 : ℕ) : ℤ) % 4 = ((kk g 0 0 : ℕ) : ℤ)
      have := kk_lt g 0 0
      omega
    | succ j ih =>
      show (lrow g j + st 4 (kk g 0 j) (kk g 0 (j + 1))) % 4 = ((kk g 0 (j + 1) : ℕ) : ℤ)
      exact st_mod4 _ _ _ (kk_lt g 0 j) (kk_lt g 0 (j + 1))
        (by have := kk_par g 0 j; have := kk_par g 0 (j + 1); omega) ih
  | succ i ih =>
    intro j
    show (lft g i j + st 4 (kk g i j) (kk g (i + 1) j)) % 4 = ((kk g (i + 1) j : ℕ) : ℤ)
    exact st_mod4 _ _ _ (kk_lt g i j) (kk_lt g (i + 1) j)
      (by have := kk_par g i j; have := kk_par g (i + 1) j; omega) (ih j)

theorem lft_row (R C : ℕ) (g : ℕ → ℕ → Bool)
    (hcell : ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j)) :
    ∀ i j, i < R → j + 1 < C →
      (lft g i (j + 1) - lft g i j = 1 ∨ lft g i (j + 1) - lft g i j = -1) := by
  intro i
  induction i with
  | zero =>
    intro j _ _
    have s := st_unit 4 (kk g 0 j) (kk g 0 (j + 1))
    have e : lft g 0 (j + 1) = lft g 0 j + st 4 (kk g 0 j) (kk g 0 (j + 1)) := rfl
    omega
  | succ i ih =>
    intro j hR hC
    have h1 := ih j (by omega) hC
    have s1 := st_unit 4 (kk g i j) (kk g (i + 1) j)
    have s2 := st_unit 4 (kk g i (j + 1)) (kk g (i + 1) (j + 1))
    have e1 : lft g (i + 1) j = lft g i j + st 4 (kk g i j) (kk g (i + 1) j) := rfl
    have e2 : lft g (i + 1) (j + 1) =
        lft g i (j + 1) + st 4 (kk g i (j + 1)) (kk g (i + 1) (j + 1)) := rfl
    have ma := lft_mod g i j
    have mb := lft_mod g i (j + 1)
    have mc := lft_mod g (i + 1) j
    have me := lft_mod g (i + 1) (j + 1)
    have la := kk_lt g i j
    have lb := kk_lt g i (j + 1)
    have lc := kk_lt g (i + 1) j
    have le := kk_lt g (i + 1) (j + 1)
    have hc : ¬ ((g i j = true ↔ g (i + 1) (j + 1) = true) ∧ (g i (j + 1) = true ↔ g (i + 1) j = true)) :=
      fun hh => hcell i j hR hC ⟨Bool.eq_iff_iff.2 hh.1, Bool.eq_iff_iff.2 hh.2⟩
    rw [kk_g g i j, kk_g g (i + 1) (j + 1), kk_g g i (j + 1), kk_g g (i + 1) j] at hc
    omega

theorem backward (R C : ℕ) (d : ℕ → ℕ → Fin 3) (g : ℕ → ℕ → Bool)
    (hg : ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      (d i j = 0 → ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j)) ∧
      (d i j = 1 → g i j = g (i + 1) (j + 1) ∧ g i (j + 1) ≠ g (i + 1) j) ∧
      (d i j = 2 → g i (j + 1) = g (i + 1) j ∧ g i j ≠ g (i + 1) (j + 1))) :
    ∃ col : ℕ → ℕ → Fin 3,
      (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
      (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
        (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
        (d i j = 2 → col i (j + 1) ≠ col (i + 1) j)) := by
  have hcell : ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j) := by
    intro i j hR hC
    obtain ⟨c0, c1, c2⟩ := hg i j hR hC
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (d i j) with h | h | h
    · exact c0 h
    · exact fun hh => (c1 h).2 hh.2
    · exact fun hh => (c2 h).2 hh.1
  refine ⟨fun i j => ⟨(lft g i j % 3).toNat, by omega⟩, ?_, ?_, ?_⟩
  · intro i j hR hC e
    simp only [Fin.mk.injEq] at e
    have r := lft_row R C g hcell i j hR hC
    omega
  · intro i j hR hC e
    simp only [Fin.mk.injEq] at e
    have s := st_unit 4 (kk g i j) (kk g (i + 1) j)
    have e1 : lft g (i + 1) j = lft g i j + st 4 (kk g i j) (kk g (i + 1) j) := rfl
    omega
  · intro i j hR hC
    obtain ⟨-, c1, c2⟩ := hg i j hR hC
    have r1 := lft_row R C g hcell i j (by omega) hC
    have s1 := st_unit 4 (kk g i j) (kk g (i + 1) j)
    have s2 := st_unit 4 (kk g i (j + 1)) (kk g (i + 1) (j + 1))
    have e1 : lft g (i + 1) j = lft g i j + st 4 (kk g i j) (kk g (i + 1) j) := rfl
    have e2 : lft g (i + 1) (j + 1) =
        lft g i (j + 1) + st 4 (kk g i (j + 1)) (kk g (i + 1) (j + 1)) := rfl
    have ma := lft_mod g i j
    have mb := lft_mod g i (j + 1)
    have mc := lft_mod g (i + 1) j
    have me := lft_mod g (i + 1) (j + 1)
    have la := kk_lt g i j
    have lb := kk_lt g i (j + 1)
    have lc := kk_lt g (i + 1) j
    have le := kk_lt g (i + 1) (j + 1)
    constructor
    · intro h1 e
      simp only [Fin.mk.injEq] at e
      have hh : lft g (i + 1) (j + 1) = lft g i j := by omega
      have hk : kk g (i + 1) (j + 1) = kk g i j := by omega
      have q := Bool.eq_iff_iff.1 (c1 h1).1
      rw [kk_g g i j, kk_g g (i + 1) (j + 1), hk] at q
      omega
    · intro h2 e
      simp only [Fin.mk.injEq] at e
      have hh : lft g (i + 1) j = lft g i (j + 1) := by omega
      have hk : kk g (i + 1) j = kk g i (j + 1) := by omega
      have q := Bool.eq_iff_iff.1 (c2 h2).1
      rw [kk_g g i (j + 1), kk_g g (i + 1) j, hk] at q
      omega

end PEqualNP.Outside.L_lib_25482

open PEqualNP.Outside.L_lib_25482 in
theorem PEqualNP.Outside.L_lib_25482 : ∀ (R C : ℕ) (d : ℕ → ℕ → Fin 3),
  ((∃ col : ℕ → ℕ → Fin 3,
      (∀ i j : ℕ, i < R → j + 1 < C → col i j ≠ col i (j + 1)) ∧
      (∀ i j : ℕ, i + 1 < R → j < C → col i j ≠ col (i + 1) j) ∧
      (∀ i j : ℕ, i + 1 < R → j + 1 < C →
        (d i j = 1 → col i j ≠ col (i + 1) (j + 1)) ∧
        (d i j = 2 → col i (j + 1) ≠ col (i + 1) j))) ↔
   (∃ g : ℕ → ℕ → Bool, ∀ i j : ℕ, i + 1 < R → j + 1 < C →
      (d i j = 0 → ¬ (g i j = g (i + 1) (j + 1) ∧ g i (j + 1) = g (i + 1) j)) ∧
      (d i j = 1 → g i j = g (i + 1) (j + 1) ∧ g i (j + 1) ≠ g (i + 1) j) ∧
      (d i j = 2 → g i (j + 1) = g (i + 1) j ∧ g i j ≠ g (i + 1) (j + 1)))) := by
  intro R C d
  constructor
  · rintro ⟨col, hH, hV, hD⟩
    exact forward R C col hH hV d hD
  · rintro ⟨g, hg⟩
    exact backward R C d g hg
