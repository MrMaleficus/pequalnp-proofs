import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139311

theorem main_aux : ∀ a d c : ℕ, ∃ c' v₁ : ℕ, ∀ v s : ℕ, v₁ ≤ v → s ≤ v ^ c →
  a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ v ^ c' := by
  intro a d c
  refine ⟨(c + 2) * d + 1, a * 3 ^ d + 3, ?_⟩
  intro v s hv hs
  have hv1 : 1 ≤ v := by omega
  have e1 : v ^ c ≤ v ^ (c + 2) := Nat.pow_le_pow_right hv1 (by omega)
  have e2 : v * (v - 1) / 2 ≤ v ^ 2 := by
    calc v * (v - 1) / 2 ≤ v * (v - 1) := Nat.div_le_self _ _
      _ ≤ v * v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = v ^ 2 := (sq v).symm
  have e3 : v ^ 2 ≤ v ^ (c + 2) := Nat.pow_le_pow_right hv1 (by omega)
  have e4 : 1 ≤ v ^ (c + 2) := Nat.one_le_pow _ _ hv1
  have hb : s + v * (v - 1) / 2 + 1 ≤ 3 * v ^ (c + 2) := by omega
  have hp : (s + v * (v - 1) / 2 + 1) ^ d ≤ (3 * v ^ (c + 2)) ^ d := Nat.pow_le_pow_left hb d
  have hq : (3 * v ^ (c + 2)) ^ d = 3 ^ d * v ^ ((c + 2) * d) := by rw [mul_pow, ← pow_mul]
  have hk : 1 ≤ v ^ ((c + 2) * d) := Nat.one_le_pow _ _ hv1
  have hvc : v ^ ((c + 2) * d + 1) = v ^ ((c + 2) * d) * v := pow_succ _ _
  have hm : v ^ ((c + 2) * d) * (a * 3 ^ d + 3) ≤ v ^ ((c + 2) * d) * v := Nat.mul_le_mul_left _ hv
  have hl : a * (s + v * (v - 1) / 2 + 1) ^ d ≤ a * (3 ^ d * v ^ ((c + 2) * d)) := by
    rw [← hq]; exact Nat.mul_le_mul_left _ hp
  rw [hvc]
  nlinarith

end PEqualNP.Outside.L_meta_139311

theorem PEqualNP.Outside.L_meta_139311 : ∀ a d c : ℕ, ∃ c' v₁ : ℕ, ∀ v s : ℕ, v₁ ≤ v → s ≤ v ^ c →
  a * (s + v * (v - 1) / 2 + 1) ^ d + 2 ≤ v ^ c' :=
  PEqualNP.Outside.L_meta_139311.main_aux
