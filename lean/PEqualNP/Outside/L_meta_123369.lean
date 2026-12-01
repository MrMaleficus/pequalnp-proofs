import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123369

def edge' (x i j : Nat) : Bool := x.testBit (j * (j - 1) / 2 + i)
def triangle' (x : Nat) : Bool := (List.range 5).any fun k =>
    (List.range k).any fun j =>
      (List.range j).any fun i => edge' x i j && edge' x i k && edge' x j k
def weight' (x : Nat) : Nat := ((List.range 10).filter fun i => x.testBit i).length
def slice' (x r : Nat) : Bool := decide (r < weight' x) || (decide (r = weight' x) && triangle' x)

theorem s1 : slice' 15 4 = true ∧ slice' 15 5 = false ∧ triangle' 15 = true := by decide
theorem s2 : slice' 613 4 = true ∧ slice' 613 5 = false ∧ triangle' 613 = false := by decide

theorem main_aux : ∀ f : Bool × Bool → Bool,
  let edge := fun (x i j : Nat) => x.testBit (j * (j - 1) / 2 + i)
  let triangle := fun x => (List.range 5).any fun k =>
    (List.range k).any fun j =>
      (List.range j).any fun i => edge x i j && edge x i k && edge x j k
  let weight := fun (x : Nat) => ((List.range 10).filter fun i => x.testBit i).length
  let slice := fun x r => decide (r < weight x) || (decide (r = weight x) && triangle x)
  ¬ (∀ x : Fin 1024, 4 ≤ weight x.val → weight x.val ≤ 5 →
    f (slice x.val 4, slice x.val 5) = triangle x.val) := by
  intro f
  dsimp only
  intro h
  have hx1 : (15 : Nat) < 1024 := by decide
  have hx2 : (613 : Nat) < 1024 := by decide
  have h1 : f (slice' 15 4, slice' 15 5) = triangle' 15 := h ⟨15, hx1⟩ (show 4 ≤ weight' 15 by decide) (show weight' 15 ≤ 5 by decide)
  have h2 : f (slice' 613 4, slice' 613 5) = triangle' 613 := h ⟨613, hx2⟩ (show 4 ≤ weight' 613 by decide) (show weight' 613 ≤ 5 by decide)
  rw [s1.1, s1.2.1, s1.2.2] at h1
  rw [s2.1, s2.2.1, s2.2.2, h1] at h2
  exact Bool.noConfusion h2

end PEqualNP.Outside.L_meta_123369

theorem PEqualNP.Outside.L_meta_123369 : ∀ f : Bool × Bool → Bool,
  let edge := fun (x i j : Nat) => x.testBit (j * (j - 1) / 2 + i)
  let triangle := fun x => (List.range 5).any fun k =>
    (List.range k).any fun j =>
      (List.range j).any fun i => edge x i j && edge x i k && edge x j k
  let weight := fun (x : Nat) => ((List.range 10).filter fun i => x.testBit i).length
  let slice := fun x r => decide (r < weight x) || (decide (r = weight x) && triangle x)
  ¬ (∀ x : Fin 1024, 4 ≤ weight x.val → weight x.val ≤ 5 →
    f (slice x.val 4, slice x.val 5) = triangle x.val) :=
  PEqualNP.Outside.L_meta_123369.main_aux
