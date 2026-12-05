import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24598
open PEqualNP.UniformTemplate


theorem assignment {α : Type} (E : α × Bool → α × Bool → Prop)
    (rev : ∀ x y i j, E (x,i) (y,j) → E (y,!j) (x,!i))
    (ok : ¬ ∃ v, Relation.TransGen E (v,true) (v,false) ∧
      Relation.TransGen E (v,false) (v,true)) :
    ∃ s : α → Bool, ∀ x y i j, E (x,i) (y,j) → s x = i → s y = j := by
  classical
  let pred (p : α × Bool) : Set (α × Bool) := {q | Relation.ReflTransGen E q p}
  let rank (p : α × Bool) := toLinearExtension (pred p)
  have mono {p q} (h : E p q) : rank p ≤ rank q :=
    toLinearExtension.monotone (show pred p ⊆ pred q from fun _ hx => hx.tail h)
  have distinct (x : α) : rank (x,true) ≠ rank (x,false) := by
    intro he
    change pred (x,true) = pred (x,false) at he
    have h₁ : (x,true) ∈ pred (x,false) := he ▸ (show (x,true) ∈ pred (x,true) from .refl)
    have h₂ : (x,false) ∈ pred (x,true) := he.symm ▸ (show (x,false) ∈ pred (x,false) from .refl)
    apply ok ⟨x, ?_, ?_⟩
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp)
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp)
  let s (x : α) := decide (rank (x,false) < rank (x,true))
  have chosen (x : α) (i : Bool) : s x = i ↔ rank (x,!i) < rank (x,i) := by
    cases i
    · simp [s, lt_iff_le_and_ne, distinct x, (distinct x).symm, not_le]
    · simp [s]
  exact ⟨s, fun x y i j h hs => (chosen y j).2
    (lt_of_lt_of_le (lt_of_le_of_lt (mono (rev x y i j h)) ((chosen x i).1 hs)) (mono h))⟩

theorem along {α : Type} {E : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, E x y → P x → P y) {x y} (path : Relation.TransGen E x y) :
    P x → P y := by
  induction path with
  | single e => exact h _ _ e
  | tail _ e ih => exact fun hx => h _ _ e (ih hx)

theorem tb_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        have : ¬ N = t := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4, h2]
    · rw [ih]
      by_cases h1 : t < N
      · have : t < N + 1 := by omega
        simp_all
      · by_cases h2 : N = t
        · subst h2; simp_all
        · have h3 : ¬ t < N + 1 := by omega
          have h4 : ¬ t < N := by omega
          simp [h3, h4]

abbrev Env (n : Nat) := Nat → Fin n
def pack {n} (e : Env n) : Nat := (e 1).val + n * ((e 2).val + n * ((e 3).val + n * (e 4).val))

theorem dig_place {n k lo d hi : Nat} (hlo : lo < n ^ k) (hd : d < n) :
    dig n (lo + n ^ k * (d + n * hi)) (k + 1) = d := by
  unfold dig
  rw [Nat.add_sub_cancel, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

theorem setDig_place {n k lo d hi : Nat} (v : Nat) (hlo : lo < n ^ k) (hd : d < n) :
    setDig n (lo + n ^ k * (d + n * hi)) (k + 1) v = lo + n ^ k * (v + n * hi) := by
  unfold setDig
  rw [dig_place hlo hd, Nat.add_sub_cancel]
  have h1 : lo + n ^ k * (d + n * hi) = (lo + n ^ k * (n * hi)) + d * n ^ k := by ring
  rw [h1, Nat.add_sub_cancel]
  ring

theorem lt2 {n x y : Nat} (hx : x < n) (hy : y < n) : x + n * y < n ^ 2 := by
  have h : n * y + n ≤ n * n := by
    have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hy)
    rw [Nat.mul_succ] at this
    exact this
  rw [pow_two]
  omega

theorem lt3 {n x y z : Nat} (hx : x < n) (hy : y < n) (hz : z < n) : x + n * y + n ^ 2 * z < n ^ 3 := by
  have h2 := lt2 hx hy
  have h : n ^ 2 * z + n ^ 2 ≤ n ^ 2 * n := by
    have := Nat.mul_le_mul_left (n ^ 2) (Nat.succ_le_of_lt hz)
    rw [Nat.mul_succ] at this
    exact this
  rw [show n ^ 3 = n ^ 2 * n by ring]
  omega

theorem lt4 {n x y z w : Nat} (hx : x < n) (hy : y < n) (hz : z < n) (hw : w < n) :
    x + n * y + n ^ 2 * z + n ^ 3 * w < n ^ 4 := by
  have h3 := lt3 hx hy hz
  have h : n ^ 3 * w + n ^ 3 ≤ n ^ 3 * n := by
    have := Nat.mul_le_mul_left (n ^ 3) (Nat.succ_le_of_lt hw)
    rw [Nat.mul_succ] at this
    exact this
  rw [show n ^ 4 = n ^ 3 * n by ring]
  omega

theorem pack_lt {n} (e : Env n) : pack e < n ^ 4 := by
  have h := lt4 (e 1).isLt (e 2).isLt (e 3).isLt (e 4).isLt
  have hp : pack e = (e 1).val + n * (e 2).val + n ^ 2 * (e 3).val + n ^ 3 * (e 4).val := by
    unfold pack; ring
  rw [hp]; exact h

theorem pack1 {n} (e : Env n) : pack e = 0 + n ^ 0 * ((e 1).val + n * ((e 2).val + n * ((e 3).val + n * (e 4).val))) := by
  unfold pack; ring
theorem pack2 {n} (e : Env n) : pack e = (e 1).val + n ^ 1 * ((e 2).val + n * ((e 3).val + n * (e 4).val)) := by
  unfold pack; ring
theorem pack3 {n} (e : Env n) : pack e = ((e 1).val + n * (e 2).val) + n ^ 2 * ((e 3).val + n * (e 4).val) := by
  unfold pack; ring
theorem pack4 {n} (e : Env n) : pack e = ((e 1).val + n * (e 2).val + n ^ 2 * (e 3).val) + n ^ 3 * ((e 4).val + n * 0) := by
  unfold pack; ring

theorem digit {n i} (e : Env n) (hi : 1 ≤ i ∧ i ≤ 4) : dig n (pack e) i = (e i).val := by
  obtain ⟨h, h'⟩ := hi
  interval_cases i
  · rw [pack1]; exact dig_place (k := 0) (by simp) (e 1).isLt
  · rw [pack2]; exact dig_place (k := 1) (by simp) (e 2).isLt
  · rw [pack3]; exact dig_place (k := 2) (lt2 (e 1).isLt (e 2).isLt) (e 3).isLt
  · rw [pack4]; exact dig_place (k := 3) (lt3 (e 1).isLt (e 2).isLt (e 3).isLt) (e 4).isLt

theorem repack {n i} (e : Env n) (v : Fin n) (hi : 1 ≤ i ∧ i ≤ 4) :
    setDig n (pack e) i v = pack (Function.update e i v) := by
  obtain ⟨h, h'⟩ := hi
  interval_cases i
  · have u1 : Function.update e 1 v 1 = v := by simp [Function.update]
    have u2 : Function.update e 1 v 2 = e 2 := by simp [Function.update]
    have u3 : Function.update e 1 v 3 = e 3 := by simp [Function.update]
    have u4 : Function.update e 1 v 4 = e 4 := by simp [Function.update]
    rw [pack1]
    refine (setDig_place (k := 0) v.val (by simp) (e 1).isLt).trans ?_
    unfold pack; rw [u1, u2, u3, u4]; ring
  · have u1 : Function.update e 2 v 1 = e 1 := by simp [Function.update]
    have u2 : Function.update e 2 v 2 = v := by simp [Function.update]
    have u3 : Function.update e 2 v 3 = e 3 := by simp [Function.update]
    have u4 : Function.update e 2 v 4 = e 4 := by simp [Function.update]
    rw [pack2]
    refine (setDig_place (k := 1) v.val (by simp) (e 2).isLt).trans ?_
    unfold pack; rw [u1, u2, u3, u4]; ring
  · have u1 : Function.update e 3 v 1 = e 1 := by simp [Function.update]
    have u2 : Function.update e 3 v 2 = e 2 := by simp [Function.update]
    have u3 : Function.update e 3 v 3 = v := by simp [Function.update]
    have u4 : Function.update e 3 v 4 = e 4 := by simp [Function.update]
    rw [pack3]
    refine (setDig_place (k := 2) v.val (lt2 (e 1).isLt (e 2).isLt) (e 3).isLt).trans ?_
    unfold pack; rw [u1, u2, u3, u4]; ring
  · have u1 : Function.update e 4 v 1 = e 1 := by simp [Function.update]
    have u2 : Function.update e 4 v 2 = e 2 := by simp [Function.update]
    have u3 : Function.update e 4 v 3 = e 3 := by simp [Function.update]
    have u4 : Function.update e 4 v 4 = v := by simp [Function.update]
    rw [pack4]
    refine (setDig_place (k := 3) v.val (lt3 (e 1).isLt (e 2).isLt (e 3).isLt) (e 4).isLt).trans ?_
    unfold pack; rw [u1, u2, u3, u4]; ring

theorem pack_surj {n t : Nat} (ht : t < n ^ 4) : ∃ e : Env n, pack e = t := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at ht
    · exact h
  have h1 := Nat.mod_add_div t n
  have h2 := Nat.mod_add_div (t / n) n
  have h3 := Nat.mod_add_div (t / n / n) n
  have h4 : t / n / n / n < n := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < n ^ 4 := ht
      _ = _ := by ring
  let e : Env n := fun i => if i = 1 then ⟨t % n, Nat.mod_lt _ hn⟩ else if i = 2 then ⟨t / n % n, Nat.mod_lt _ hn⟩
    else if i = 3 then ⟨t / n / n % n, Nat.mod_lt _ hn⟩ else ⟨t / n / n / n, h4⟩
  refine ⟨e, ?_⟩
  have e1 : (e 1).val = t % n := rfl
  have e2 : (e 2).val = t / n % n := rfl
  have e3 : (e 3).val = t / n / n % n := rfl
  have e4 : (e 4).val = t / n / n / n := rfl
  unfold pack
  rw [e1, e2, e3, e4, h3, h2, h1]


def deps : Rule → Nat
  | .and a b | .or a b => max a b
  | .not a | .ex _ a => a
  | _ => 0

theorem rl_len (n m : Nat) (ls : List Rule) (p : List Nat) : (round n 4 m ls p).length = ls.length := by
  induction ls using List.reverseRecOn with
  | nil => rfl
  | append_singleton ls r ih => simpa [PEqualNP.UniformTemplate.round,List.foldl_append] using ih

theorem keep {a : List Nat} (b : List Nat) {i : Nat} (hi : i-1 < a.length) :
    getRel (a++b) i = getRel a i := by
  simp [getRel, List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

def positiveReads : Rule → Prop
  | .and a b | .or a b => 0 < a ∧ 0 < b
  | .not a | .ex _ a => 0 < a
  | _ => True
theorem extendEval {n m} (p a b : List Nat) (r : Rule) (h : deps r ≤ a.length)
    (hp : positiveReads r) : evalRule n 4 m p (a++b) r = evalRule n 4 m p a r := by
  cases r <;> simp only [deps,positiveReads,max_le_iff] at h hp <;>
    simp only [evalRule] <;> try rfl
  all_goals simp (disch := omega) only [keep (a:=a) b]

theorem rule_read {n m : Nat} (ls : List Rule) (p : List Nat) {i : Nat} {r : Rule}
    (atI : ls[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) :
    getRel (round n 4 m ls p) (i+1) = evalRule n 4 m p (round n 4 m ls p) r := by
  induction ls using List.reverseRecOn with
  | nil => simp at atI
  | append_singleton ls new ih =>
    let s := round n 4 m ls p
    change getRel (round n 4 m (ls++[new]) p) _ = _
    have eqs : round n 4 m (ls++[new]) p = s ++ [evalRule n 4 m p s new] := by simp [s,PEqualNP.UniformTemplate.round,List.foldl_append]
    rw [eqs]
    by_cases hi : i < ls.length
    · rw [List.getElem?_append_left hi] at atI
      have hs : i < s.length := by simpa [s,rl_len] using hi
      rw [keep _ (by omega),extendEval _ _ _ _ (by omega) hp]
      exact ih atI
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at atI
      have hl : i = ls.length := by
        by_contra hn
        have : [new][i-ls.length]? = none := List.getElem?_eq_none (by simp; omega)
        simp_all
      subst i
      simp at atI
      subst r
      have hs : s.length = ls.length := rl_len _ _ _ _
      rw [extendEval _ _ _ _ (by omega) hp]
      simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_append_right (show s.length ≤ ls.length by omega),← hs]

def Holds {n : Nat} (s : List Nat) (i : Nat) (e : Env n) : Prop :=
  (getRel s i).testBit (pack e) = true
def Tag {n : Nat} (s : List Nat) (i : Nat) (P : Env n → Prop) : Prop :=
  ∀ e, Holds s i e ↔ P e

def Sem {n} (m : Nat) (p s : List Nat) (e : Env n) : Rule → Prop
  | .E x y => adj m (e x) (e y) = true
  | .eq x y => e x = e y
  | .lt x y => e x < e y
  | .and i j => Holds s i e ∧ Holds s j e
  | .or i j => Holds s i e ∨ Holds s j e
  | .not i => ¬ Holds s i e
  | .prev i => Holds p i e
  | .ex x i => ∃ v : Fin n, Holds s i (Function.update e x v)
def varsOK : Rule → Prop
  | .E x y | .eq x y | .lt x y => (1 ≤ x ∧ x ≤ 4) ∧ (1 ≤ y ∧ y ≤ 4)
  | .ex x _ => 1 ≤ x ∧ x ≤ 4
  | _ => True

theorem ruleSem {n m : Nat} {rules : List Rule} {p : List Nat} {i : Nat} {r : Rule}
    (atI : rules[i]? = some r) (hd : deps r ≤ i) (hp : positiveReads r) (hv : varsOK r) (e : Env n) :
    Holds (round n 4 m rules p) (i+1) e ↔ Sem m p (round n 4 m rules p) e r := by
  unfold Holds
  rw [rule_read _ _ atI hd hp]
  cases r with
  | E x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | eq x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2,Fin.ext_iff]
  | lt x y => simp [evalRule,Sem,tb_maskOf,pack_lt,digit e hv.1,digit e hv.2]
  | and i j => simp [evalRule,Sem,Holds,Nat.testBit_and]
  | or i j => simp [evalRule,Sem,Holds,Nat.testBit_or]
  | not i => simp [evalRule,Sem,Holds,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,pack_lt]
  | prev i => rfl
  | ex x i =>
    simp only [evalRule,Sem,tb_maskOf,pack_lt,decide_true,Bool.true_and,List.any_eq_true,List.mem_range,Holds]
    constructor
    · rintro ⟨v,hv',h⟩
      exact ⟨⟨v,hv'⟩,by simpa only [← repack e (⟨v,hv'⟩ : Fin n) hv] using h⟩
    · rintro ⟨v,h⟩
      exact ⟨v,v.isLt,by rwa [repack e v hv]⟩


def Least {n} (P : Fin n → Prop) (x : Fin n) : Prop :=
  P x ∧ ¬ ∃ y, y < x ∧ P y
theorem select {n} {P : Fin n → Prop} (h : ∃ x, P x) : ∃ x, Least P x := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter P
  have hs : s.Nonempty := by simpa [s,Finset.Nonempty] using h
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  rintro ⟨y,lt,hy⟩
  exact (not_lt_of_ge (s.min'_le y (by simpa [s] using hy))) lt
theorem least_iff {n} {P : Fin n → Prop} {a : Fin n} (ha : Least P a) (x : Fin n) :
    Least P x ↔ x = a := by
  constructor
  · intro hx
    exact le_antisymm (le_of_not_gt (fun h => hx.2 ⟨a,h,ha.1⟩))
      (le_of_not_gt (fun h => ha.2 ⟨x,h,hx.1⟩))
  · rintro rfl; exact ha

def reach {V : Type} (D : V → V → Prop) : Nat → V → V → Prop
  | 0, _, _ => False
  | k+1, p, q => reach D k p q ∨ D p q ∨ ∃ z, reach D k p z ∧ D z q
theorem grow {V} {D : V → V → Prop} {j k p q} (h : j ≤ k) (hr : reach D j p q) :
    reach D k p q := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

theorem complete {V : Type} [Fintype V] (D : V → V → Prop) {K : Nat}
    (hk : Fintype.card (V × V) < K) (p q : V) :
    reach D K p q ↔ Relation.TransGen D p q := by
  classical
  constructor
  · intro h
    clear hk
    induction K generalizing p q with
    | zero => exact False.elim h
    | succ k ih =>
      rcases h with h | h | ⟨z,hz,h⟩
      · exact ih _ _ h
      · exact .single h
      · exact (ih _ _ hz).tail h
  · let S (k : Nat) := Finset.univ.filter (fun z : V × V => reach D k z.1 z.2)
    have sub (k : Nat) : S k ⊆ S (k+1) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (Finset.mem_filter.mp hz).2⟩
    obtain ⟨j,hj,fix⟩ : ∃ j, j < K ∧ S j = S (j+1) := by
      by_contra! h
      have hc : ∀ i, i ≤ K → i ≤ (S i).card := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          intro hle
          have sz := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub i,h i (by omega)⟩)
          have := ih (by omega)
          omega
      have := hc K (by omega)
      have := Finset.card_le_univ (S K)
      omega
    have back {x y : V} (h : reach D (j+1) x y) : reach D j x y := by
      have hm : (x,y) ∈ S (j+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [← fix] at hm
      exact (Finset.mem_filter.mp hm).2
    intro path
    apply grow (Nat.le_of_lt hj) (D:=D)
    induction path with
    | single h => exact back (Or.inr (Or.inl h))
    | tail _ h ih => exact back (Or.inr (Or.inr ⟨_,ih,h⟩))

private def ternary (color : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => color 0 + 3 * ternary (fun i => color (i + 1)) k

private lemma ternary_lt (color : Nat → Nat) (bound : ∀ i, color i < 3) (k : Nat) :
    ternary color k < 3 ^ k := by
  induction k generalizing color with
  | zero => simp only [ternary, Nat.pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    rw [ternary, Nat.pow_succ]
    have htail := ih (fun i => color (i + 1)) (fun i => bound (i + 1))
    have hfirst := bound 0
    omega

private lemma ternary_digit (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (k u : Nat) (hu : u < k) : dig 3 (ternary color k) (u + 1) = color u := by
  induction k generalizing color u with
  | zero => omega
  | succ k ih =>
    cases u with
    | zero =>
      change (color 0 + 3 * ternary (fun i => color (i + 1)) k) / 1 % 3 = color 0
      rw [Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound 0)]
    | succ u =>
      have hdiv : ternary color (k + 1) / 3 = ternary (fun i => color (i + 1)) k := by
        rw [ternary, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (bound 0),
          Nat.zero_add]
      have heq := ih (fun i => color (i + 1)) (fun i => bound (i + 1)) u (by omega)
      unfold dig at heq ⊢
      simp only [Nat.add_sub_cancel] at heq ⊢
      rw [show 3 ^ (u + 1) = 3 * 3 ^ u by rw [Nat.pow_succ, Nat.mul_comm],
        ← Nat.div_div_eq_div_mul, hdiv]
      exact heq

private lemma color_sound (n m : Nat) (color : Nat → Nat) (bound : ∀ i, color i < 3)
    (proper : ∀ x y, x < n → y < n → adj m x y = true → color x ≠ color y) :
    threeCol n m = true := by
  rw [threeCol, List.any_eq_true]
  refine ⟨ternary color n, List.mem_range.mpr (ternary_lt color bound n), ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  have hx' := List.mem_range.mp hx
  have hy' := List.mem_range.mp hy
  rw [ternary_digit color bound n x hx', ternary_digit color bound n y hy']
  cases h : adj m x y with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact proper x y hx' hy' h
theorem graphColor (n m : Nat) : threeCol n m = true ↔
    ∃ c : Fin n → Fin 3, ∀ x y : Fin n, adj m x y = true → c x ≠ c y := by
  constructor
  · intro h
    simp only [threeCol,List.any_eq_true,List.all_eq_true,List.mem_range] at h
    obtain ⟨c,_,hc⟩ := h
    refine ⟨fun x => ⟨dig 3 c (x.val+1),Nat.mod_lt _ (by decide)⟩,?_⟩
    intro x y he eq
    have heq := congrArg Fin.val eq
    have hxy := hc x x.isLt y y.isLt
    change dig 3 c (x.val+1) = dig 3 c (y.val+1) at heq
    simp [he,heq] at hxy
  · rintro ⟨c,hc⟩
    let color (i : Nat) := if h : i<n then (c ⟨i,h⟩).val else 0
    apply color_sound n m color
    · intro i; dsimp [color]; split <;> first | exact Fin.isLt _ | decide
    · intro x y hx hy he
      simpa [color,hx,hy,Fin.ext_iff] using hc ⟨x,hx⟩ ⟨y,hy⟩ he

theorem adjS (m u v : Nat) : adj m u v = adj m v u := by
  unfold adj pairIdx
  rw [min_comm,max_comm,bne_comm]

theorem next {α : Type} (D : α × Bool → α × Bool → Prop) (k : Nat) (x : α) (s : Bool) (y : α) (u : Bool) :
    reach D (k + 1) (x, s) (y, u) ↔ reach D k (x, s) (y, u) ∨ (D (x, s) (y, u) ∨
      ((∃ z, reach D k (x, s) (z, true) ∧ D (z, true) (y, u)) ∨ (∃ z, reach D k (x, s) (z, false) ∧ D (z, false) (y, u)))) := by
  show reach D k (x, s) (y, u) ∨ D (x, s) (y, u) ∨ (∃ z, reach D k (x, s) z ∧ D z (y, u)) ↔ _
  constructor
  · rintro (h | h | ⟨⟨z, b⟩, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · cases b
      · exact Or.inr (Or.inr (Or.inr ⟨z, h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨z, h1, h2⟩))
  · rintro (h | h | ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨(z, true), h1, h2⟩)
    · exact Or.inr (Or.inr ⟨(z, false), h1, h2⟩)

def Tri {n} (m : Nat) (a b c : Fin n) : Prop :=
  adj m a b = true ∧ adj m a c = true ∧ adj m b c = true ∧
  ∀ v : Fin n, adj m a v = true ∨ adj m b v = true ∨ adj m c v = true ∨ v = a ∨ v = b ∨ v = c

def pick (A B C : Bool) : Bool → Option (Fin 3)
  | true => if A = false then some 0 else if B = false then some 1 else if C = false then some 2 else none
  | false => if C = false then some 2 else if B = false then some 1 else if A = false then some 0 else none

def col {n} (m : Nat) (a b c x : Fin n) (s : Bool) : Option (Fin 3) :=
  pick (adj m a x) (adj m b x) (adj m c x) s
def rest {n} (a b c x : Fin n) : Prop := x ≠ a ∧ x ≠ b ∧ x ≠ c
def conf {n} (m : Nat) (a b c x : Fin n) (s : Bool) (y : Fin n) (t : Bool) : Prop :=
  (col m a b c x s = some 0 ∧ col m a b c y t = some 0) ∨
  ((col m a b c x s = some 1 ∧ col m a b c y t = some 1) ∨
  (col m a b c x s = some 2 ∧ col m a b c y t = some 2))
def dead {n} (m : Nat) (a b c x : Fin n) : Prop :=
  adj m a x = true ∧ (adj m b x = true ∧ adj m c x = true)
def step {n} (m : Nat) (a b c : Fin n) (p q : Fin n × Bool) : Prop :=
  rest a b c p.1 ∧ (rest a b c q.1 ∧
  ((adj m p.1 q.1 = true ∧ conf m a b c p.1 p.2 q.1 (!q.2)) ∨ (p.1 = q.1 ∧ (q.2 = (!p.2) ∧ dead m a b c p.1))))

theorem pick_cover : ∀ (A B C : Bool) (k : Fin 3), (A = true → k ≠ 0) → (B = true → k ≠ 1) → (C = true → k ≠ 2) →
    (A = true ∨ B = true ∨ C = true) → (pick A B C true = some k ∨ pick A B C false = some k) := by decide
theorem pick_ok : ∀ (A B C : Bool) (s : Bool) (k : Fin 3), pick A B C s = some k →
    (A = true → k ≠ 0) ∧ (B = true → k ≠ 1) ∧ (C = true → k ≠ 2) := by decide
theorem pick_some : ∀ (A B C : Bool) (s : Bool), ¬ (A = true ∧ (B = true ∧ C = true)) →
    ∃ k, pick A B C s = some k := by decide
theorem sig_inj : ∀ p q r x y : Fin 3, p ≠ q → p ≠ r → q ≠ r →
    (if x = p then (0 : Fin 3) else if x = q then 1 else 2) = (if y = p then (0 : Fin 3) else if y = q then 1 else 2) →
    x = y := by decide
theorem three_cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
theorem no_fourth : ∀ k : Fin 3, k ≠ 0 → k ≠ 1 → k ≠ 2 → False := by decide

theorem pickT0 : ∀ A B C : Bool, (¬ (A = true)) ↔ pick A B C true = some 0 := by decide
theorem pickT1 : ∀ A B C : Bool, ((A = true) ∧ (¬ (B = true))) ↔ pick A B C true = some 1 := by decide
theorem pickT2 : ∀ A B C : Bool, ((A = true) ∧ ((B = true) ∧ (¬ (C = true)))) ↔ pick A B C true = some 2 := by decide
theorem pickF2 : ∀ A B C : Bool, (¬ (C = true)) ↔ pick A B C false = some 2 := by decide
theorem pickF1 : ∀ A B C : Bool, ((C = true) ∧ (¬ (B = true))) ↔ pick A B C false = some 1 := by decide
theorem pickF0 : ∀ A B C : Bool, ((C = true) ∧ ((B = true) ∧ (¬ (A = true)))) ↔ pick A B C false = some 0 := by decide
theorem colT0 {n} (m : Nat) (a b c x : Fin n) : (¬ (adj m a x = true)) ↔ col m a b c x true = some 0 := pickT0 _ _ _
theorem colT1 {n} (m : Nat) (a b c x : Fin n) :
    ((adj m a x = true) ∧ (¬ (adj m b x = true))) ↔ col m a b c x true = some 1 := pickT1 _ _ _
theorem colT2 {n} (m : Nat) (a b c x : Fin n) :
    ((adj m a x = true) ∧ ((adj m b x = true) ∧ (¬ (adj m c x = true)))) ↔ col m a b c x true = some 2 := pickT2 _ _ _
theorem colF2 {n} (m : Nat) (a b c x : Fin n) : (¬ (adj m c x = true)) ↔ col m a b c x false = some 2 := pickF2 _ _ _
theorem colF1 {n} (m : Nat) (a b c x : Fin n) :
    ((adj m c x = true) ∧ (¬ (adj m b x = true))) ↔ col m a b c x false = some 1 := pickF1 _ _ _
theorem colF0 {n} (m : Nat) (a b c x : Fin n) :
    ((adj m c x = true) ∧ ((adj m b x = true) ∧ (¬ (adj m a x = true)))) ↔ col m a b c x false = some 0 := pickF0 _ _ _

theorem triple {n} (m : Nat) (a b c : Fin n) (h : Tri m a b c) :
    (∃ χ : Fin n → Fin 3, ∀ u v : Fin n, adj m u v = true → χ u ≠ χ v) ↔
    ¬ ∃ v : Fin n, Relation.TransGen (step m a b c) (v, true) (v, false) ∧
      Relation.TransGen (step m a b c) (v, false) (v, true) := by
  classical
  obtain ⟨ab, ac, bc, seen⟩ := h
  have loop : ∀ u : Fin n, adj m u u = false := by intro u; simp [adj]
  have sym : ∀ u v : Fin n, adj m u v = adj m v u := fun u v => adjS m u v
  have hab : a ≠ b := fun e => by rw [e, loop] at ab; exact Bool.false_ne_true ab
  have hac : a ≠ c := fun e => by rw [e, loop] at ac; exact Bool.false_ne_true ac
  have hbc : b ≠ c := fun e => by rw [e, loop] at bc; exact Bool.false_ne_true bc
  have near (x : Fin n) (rx : rest a b c x) : adj m a x = true ∨ adj m b x = true ∨ adj m c x = true := by
    rcases seen x with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h rx.1
    · exact absurd h rx.2.1
    · exact absurd h rx.2.2
  constructor
  · rintro ⟨χ0, h0⟩
    obtain ⟨χ, hχ, ca, cb, cc⟩ : ∃ χ : Fin n → Fin 3,
        (∀ u v : Fin n, adj m u v = true → χ u ≠ χ v) ∧ χ a = 0 ∧ χ b = 1 ∧ χ c = 2 := by
      have kab := h0 a b ab
      have kac := h0 a c ac
      have kbc := h0 b c bc
      refine ⟨fun v => if χ0 v = χ0 a then 0 else if χ0 v = χ0 b then 1 else 2, ?_, ?_, ?_, ?_⟩
      · intro u v huv he
        exact h0 u v huv (sig_inj (χ0 a) (χ0 b) (χ0 c) (χ0 u) (χ0 v) kab kac kbc he)
      · simp
      · simp [kab.symm]
      · simp [kac.symm, kbc.symm]
    have allowed (x : Fin n) : (adj m a x = true → χ x ≠ 0) ∧ (adj m b x = true → χ x ≠ 1) ∧
        (adj m c x = true → χ x ≠ 2) := by
      refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
      · have := (hχ a x hx).symm; rwa [ca] at this
      · have := (hχ b x hx).symm; rwa [cb] at this
      · have := (hχ c x hx).symm; rwa [cc] at this
    have covered (x : Fin n) (rx : rest a b c x) :
        col m a b c x true = some (χ x) ∨ col m a b c x false = some (χ x) := by
      obtain ⟨h1, h2, h3⟩ := allowed x
      exact pick_cover _ _ _ _ h1 h2 h3 (near x rx)
    let tr (x : Fin n) : Bool := decide (col m a b c x true = some (χ x))
    have val (x : Fin n) (rx : rest a b c x) (s : Bool) (hs : tr x = s) : col m a b c x s = some (χ x) := by
      cases s
      · have hno : ¬ col m a b c x true = some (χ x) := by simpa [tr] using hs
        exact (covered x rx).resolve_left hno
      · simpa [tr] using hs
    have sound : ∀ p q : Fin n × Bool, step m a b c p q → tr p.1 = p.2 → tr q.1 = q.2 := by
      rintro ⟨x, s⟩ ⟨y, u⟩ hst hx
      unfold step at hst
      dsimp only at hst hx ⊢
      obtain ⟨rx, ry, hstep⟩ := hst
      rcases hstep with ⟨he, hcf⟩ | ⟨_, _, hd⟩
      · by_contra hne
        have hy : tr y = !u := by
          revert hne; cases tr y <;> cases u <;> simp
        have vx := val x rx s hx
        have vy := val y ry (!u) hy
        have same : χ x = χ y := by
          unfold conf at hcf
          rw [vx, vy] at hcf
          rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact (Option.some.inj h1).trans (Option.some.inj h2).symm
        exact hχ x y he same
      · exfalso
        obtain ⟨h1, h2, h3⟩ := allowed x
        obtain ⟨d1, d2, d3⟩ := hd
        exact no_fourth _ (h1 d1) (h2 d2) (h3 d3)
    rintro ⟨v, h1, h2⟩
    have hf := along (P := fun p : Fin n × Bool => tr p.1 = p.2) sound h1
    have ht := along (P := fun p : Fin n × Bool => tr p.1 = p.2) sound h2
    dsimp only at hf ht
    cases htv : tr v <;> simp [htv] at hf ht
  · intro ok
    have csym : ∀ (x : Fin n) (s : Bool) (y : Fin n) (t : Bool),
        conf m a b c x s y t → conf m a b c y t x s := by
      intro x s y t hcf
      unfold conf at hcf ⊢
      rcases hcf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    have rev : ∀ (x y : Fin n) (i j : Bool), step m a b c (x, i) (y, j) → step m a b c (y, !j) (x, !i) := by
      intro x y i j hst
      unfold step at hst ⊢
      dsimp only at hst ⊢
      obtain ⟨rx, ry, hstep⟩ := hst
      refine ⟨ry, rx, ?_⟩
      rcases hstep with ⟨he, hcf⟩ | ⟨hxy, hj, hd⟩
      · left
        refine ⟨(sym y x).trans he, ?_⟩
        rw [Bool.not_not]
        exact csym _ _ _ _ hcf
      · right
        subst hxy
        subst hj
        exact ⟨rfl, by simp, hd⟩
    obtain ⟨s, hs⟩ := assignment (step m a b c) rev ok
    have alive (x : Fin n) (rx : rest a b c x) : ¬ dead m a b c x := by
      intro hd
      have hst : step m a b c (x, s x) (x, !(s x)) := by
        unfold step
        exact ⟨rx, rx, Or.inr ⟨rfl, rfl, hd⟩⟩
      have := hs x x (s x) (!(s x)) hst rfl
      revert this
      cases s x <;> simp
    let χ (v : Fin n) : Fin 3 :=
      if v = a then 0 else if v = b then 1 else if v = c then 2 else (col m a b c v (s v)).getD 0
    have χa : χ a = 0 := by simp [χ]
    have χb : χ b = 1 := by simp [χ, hab.symm]
    have χc : χ c = 2 := by simp [χ, hac.symm, hbc.symm]
    have χr (x : Fin n) (rx : rest a b c x) : col m a b c x (s x) = some (χ x) := by
      obtain ⟨k, hk⟩ := pick_some (adj m a x) (adj m b x) (adj m c x) (s x) (alive x rx)
      have hk' : col m a b c x (s x) = some k := hk
      simp [χ, rx.1, rx.2.1, rx.2.2, hk']
    have fromTri (x : Fin n) (rx : rest a b c x) : (adj m a x = true → χ x ≠ 0) ∧
        (adj m b x = true → χ x ≠ 1) ∧ (adj m c x = true → χ x ≠ 2) :=
      pick_ok _ _ _ _ _ (χr x rx)
    have inTri (x : Fin n) (nx : ¬ rest a b c x) : x = a ∨ x = b ∨ x = c := by
      by_contra hcon
      exact nx ⟨fun h => hcon (Or.inl h), fun h => hcon (Or.inr (Or.inl h)), fun h => hcon (Or.inr (Or.inr h))⟩
    refine ⟨χ, ?_⟩
    intro u v he
    by_cases ru : rest a b c u
    · by_cases rv : rest a b c v
      · intro heq
        have hu := χr u ru
        have hv := χr v rv
        have hcf : conf m a b c u (s u) v (!(!(s v))) := by
          rw [Bool.not_not]
          unfold conf
          rcases three_cases (χ u) with h | h | h
          · exact Or.inl ⟨by rw [hu, h], by rw [hv, ← heq, h]⟩
          · exact Or.inr (Or.inl ⟨by rw [hu, h], by rw [hv, ← heq, h]⟩)
          · exact Or.inr (Or.inr ⟨by rw [hu, h], by rw [hv, ← heq, h]⟩)
        have hst : step m a b c (u, s u) (v, !(s v)) := by
          unfold step
          exact ⟨ru, rv, Or.inl ⟨he, hcf⟩⟩
        have := hs u v (s u) (!(s v)) hst rfl
        revert this
        cases s v <;> simp
      · obtain ⟨f1, f2, f3⟩ := fromTri u ru
        rcases inTri v rv with hv | hv | hv
        · rw [hv] at he ⊢; rw [χa]; exact f1 ((sym a u).trans he)
        · rw [hv] at he ⊢; rw [χb]; exact f2 ((sym b u).trans he)
        · rw [hv] at he ⊢; rw [χc]; exact f3 ((sym c u).trans he)
    · by_cases rv : rest a b c v
      · obtain ⟨f1, f2, f3⟩ := fromTri v rv
        rcases inTri u ru with hu | hu | hu
        · rw [hu] at he ⊢; rw [χa]; exact (f1 he).symm
        · rw [hu] at he ⊢; rw [χb]; exact (f2 he).symm
        · rw [hu] at he ⊢; rw [χc]; exact (f3 he).symm
      · rcases inTri u ru with hu | hu | hu <;> rcases inTri v rv with hv | hv | hv <;>
          rw [hu, hv] at he ⊢ <;>
          first
            | (rw [loop] at he; exact absurd he (by decide))
            | (rw [χa, χb]; decide) | (rw [χa, χc]; decide) | (rw [χb, χa]; decide)
            | (rw [χb, χc]; decide) | (rw [χc, χa]; decide) | (rw [χc, χb]; decide)

theorem colorPath {n} {m} {a b c : Fin n} (h : Tri m a b c) :
    threeCol n m = true ↔ ¬ ∃ x : Fin n, Relation.TransGen (step m a b c) (x, true) (x, false) ∧
      Relation.TransGen (step m a b c) (x, false) (x, true) := by
  rw [graphColor]
  exact triple m a b c h


def program : List Rule := [
  .prev 216,
  .prev 223,
  .prev 230,
  .prev 237,
  .E 1 4,
  .E 2 4,
  .E 3 4,
  .eq 4 1,
  .eq 4 2,
  .eq 4 3,
  .or 9 10,
  .or 8 11,
  .or 7 12,
  .or 6 13,
  .or 5 14,
  .not 15,
  .ex 4 16,
  .not 17,
  .E 1 2,
  .E 1 3,
  .E 2 3,
  .and 21 18,
  .and 20 22,
  .and 19 23,
  .ex 3 24,
  .ex 2 25,
  .eq 1 2,
  .and 27 26,
  .ex 1 28,
  .lt 2 1,
  .and 30 29,
  .ex 2 31,
  .not 32,
  .and 26 33,
  .and 34 25,
  .ex 1 35,
  .eq 2 3,
  .and 37 36,
  .ex 2 38,
  .lt 3 2,
  .and 40 39,
  .ex 3 41,
  .not 42,
  .and 36 43,
  .and 44 24,
  .ex 2 45,
  .and 34 46,
  .ex 1 47,
  .eq 3 4,
  .and 49 48,
  .ex 3 50,
  .lt 4 3,
  .and 52 51,
  .ex 4 53,
  .not 54,
  .and 48 55,
  .eq 1 4,
  .and 57 34,
  .ex 1 58,
  .eq 2 4,
  .and 60 44,
  .ex 2 61,
  .and 49 56,
  .ex 3 63,
  .or 62 64,
  .or 59 65,
  .E 4 1,
  .and 59 67,
  .ex 4 68,
  .and 62 67,
  .ex 4 70,
  .and 64 67,
  .ex 4 72,
  .and 66 8,
  .ex 4 74,
  .not 75,
  .not 69,
  .not 71,
  .not 73,
  .and 69 78,
  .and 71 79,
  .and 69 81,
  .and 73 78,
  .and 71 77,
  .and 73 84,
  .and 71 73,
  .and 69 86,
  .E 4 2,
  .and 59 88,
  .ex 4 89,
  .and 62 88,
  .ex 4 91,
  .and 64 88,
  .ex 4 93,
  .and 66 9,
  .ex 4 95,
  .not 96,
  .not 90,
  .not 92,
  .not 94,
  .and 90 99,
  .and 92 100,
  .and 90 102,
  .and 94 99,
  .and 92 98,
  .and 94 105,
  .and 92 94,
  .and 90 107,
  .E 4 3,
  .and 59 109,
  .ex 4 110,
  .and 62 109,
  .ex 4 112,
  .and 64 109,
  .ex 4 114,
  .and 66 10,
  .ex 4 116,
  .not 117,
  .not 111,
  .not 113,
  .not 115,
  .and 111 120,
  .and 113 121,
  .and 111 123,
  .and 115 120,
  .and 113 119,
  .and 115 126,
  .and 113 115,
  .and 111 128,
  .and 85 98,
  .and 83 101,
  .and 79 103,
  .or 131 132,
  .or 130 133,
  .and 19 134,
  .and 97 135,
  .and 76 136,
  .and 85 106,
  .and 83 104,
  .and 79 100,
  .or 139 140,
  .or 138 141,
  .and 19 142,
  .and 27 87,
  .or 143 144,
  .and 97 145,
  .and 76 146,
  .and 77 98,
  .and 80 101,
  .and 82 103,
  .or 149 150,
  .or 148 151,
  .and 19 152,
  .or 153 144,
  .and 97 154,
  .and 76 155,
  .and 77 106,
  .and 80 104,
  .and 82 100,
  .or 158 159,
  .or 157 160,
  .and 19 161,
  .and 97 162,
  .and 76 163,
  .and 127 98,
  .and 125 101,
  .and 121 103,
  .or 166 167,
  .or 165 168,
  .E 3 2,
  .and 170 169,
  .and 97 171,
  .and 118 172,
  .and 127 106,
  .and 125 104,
  .and 121 100,
  .or 175 176,
  .or 174 177,
  .and 170 178,
  .eq 3 2,
  .and 180 129,
  .or 179 181,
  .and 97 182,
  .and 118 183,
  .and 119 98,
  .and 122 101,
  .and 124 103,
  .or 186 187,
  .or 185 188,
  .and 170 189,
  .or 190 181,
  .and 97 191,
  .and 118 192,
  .and 119 106,
  .and 122 104,
  .and 124 100,
  .or 195 196,
  .or 194 197,
  .and 170 198,
  .and 97 199,
  .and 118 200,
  .and 37 1,
  .ex 2 202,
  .and 37 2,
  .ex 2 204,
  .and 37 3,
  .ex 2 206,
  .and 37 4,
  .ex 2 208,
  .and 205 193,
  .ex 3 210,
  .and 203 173,
  .ex 3 212,
  .or 211 213,
  .or 137 214,
  .or 1 215,
  .and 205 201,
  .ex 3 217,
  .and 203 184,
  .ex 3 219,
  .or 218 220,
  .or 147 221,
  .or 2 222,
  .and 209 193,
  .ex 3 224,
  .and 207 173,
  .ex 3 226,
  .or 225 227,
  .or 156 228,
  .or 3 229,
  .and 209 201,
  .ex 3 231,
  .and 207 184,
  .ex 3 233,
  .or 232 234,
  .or 164 235,
  .or 4 236,
  .eq 2 1,
  .and 230 223,
  .and 238 239,
  .ex 2 240,
  .ex 1 241,
  .not 242,
  .ex 1 243
]

def Inv {n} (m : Nat) (a b c : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag p 216 (fun e => reach (step m a b c) k (e 1,false) (e 2,false)) ∧
  Tag p 223 (fun e => reach (step m a b c) k (e 1,false) (e 2,true)) ∧
  Tag p 230 (fun e => reach (step m a b c) k (e 1,true) (e 2,false)) ∧
  Tag p 237 (fun e => reach (step m a b c) k (e 1,true) (e 2,true))
def GoodAnswer {n} (m : Nat) (a b c : Fin n) (k : Nat) (p : List Nat) : Prop :=
  Tag (n:=n) p 244 (fun _ => ¬ (∃ x : Fin n, (reach (step m a b c) k (x,true) (x,false)) ∧ (reach (step m a b c) k (x,false) (x,true))))
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem roundSpec {n} (m : Nat) (a b c : Fin n)
    (ha : Least (fun x => ∃ y z, Tri m x y z) a) (hb : Least (fun y => ∃ z, Tri m a y z) b)
    (hc : Least (fun z => Tri m a b z) c) (k : Nat) (p : List Nat) (hp : Inv m a b c k p) :
    Inv m a b c (k+1) (round n 4 m program p) ∧ GoodAnswer m a b c (k+1) (round n 4 m program p) := by
  classical
  obtain ⟨pff,pft,ptf,ptt⟩ := hp
  have h1 (e : Env n) : Holds (round n 4 m program p) 1 e ↔ reach (step m a b c) k (e 1,false) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=0) (r:=.prev 216) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pff e
  have h2 (e : Env n) : Holds (round n 4 m program p) 2 e ↔ reach (step m a b c) k (e 1,false) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=1) (r:=.prev 223) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact pft e
  have h3 (e : Env n) : Holds (round n 4 m program p) 3 e ↔ reach (step m a b c) k (e 1,true) (e 2,false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=2) (r:=.prev 230) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptf e
  have h4 (e : Env n) : Holds (round n 4 m program p) 4 e ↔ reach (step m a b c) k (e 1,true) (e 2,true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=3) (r:=.prev 237) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    exact ptt e
  have h5 (e : Env n) : Holds (round n 4 m program p) 5 e ↔ adj m (e 1) (e 4) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=4) (r:=.E 1 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h6 (e : Env n) : Holds (round n 4 m program p) 6 e ↔ adj m (e 2) (e 4) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=5) (r:=.E 2 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h7 (e : Env n) : Holds (round n 4 m program p) 7 e ↔ adj m (e 3) (e 4) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=6) (r:=.E 3 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h8 (e : Env n) : Holds (round n 4 m program p) 8 e ↔ e 4 = e 1 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=7) (r:=.eq 4 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h9 (e : Env n) : Holds (round n 4 m program p) 9 e ↔ e 4 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=8) (r:=.eq 4 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h10 (e : Env n) : Holds (round n 4 m program p) 10 e ↔ e 4 = e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=9) (r:=.eq 4 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h11 (e : Env n) : Holds (round n 4 m program p) 11 e ↔ (e 4 = e 2) ∨ (e 4 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=10) (r:=.or 9 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h9,h10,Function.update]
  have h12 (e : Env n) : Holds (round n 4 m program p) 12 e ↔ (e 4 = e 1) ∨ ((e 4 = e 2) ∨ (e 4 = e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=11) (r:=.or 8 11) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h8,h11,Function.update]
  have h13 (e : Env n) : Holds (round n 4 m program p) 13 e ↔ (adj m (e 3) (e 4) = true) ∨ ((e 4 = e 1) ∨ ((e 4 = e 2) ∨ (e 4 = e 3))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=12) (r:=.or 7 12) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h7,h12,Function.update]
  have h14 (e : Env n) : Holds (round n 4 m program p) 14 e ↔ (adj m (e 2) (e 4) = true) ∨ ((adj m (e 3) (e 4) = true) ∨ ((e 4 = e 1) ∨ ((e 4 = e 2) ∨ (e 4 = e 3)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=13) (r:=.or 6 13) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h6,h13,Function.update]
  have h15 (e : Env n) : Holds (round n 4 m program p) 15 e ↔ (adj m (e 1) (e 4) = true) ∨ ((adj m (e 2) (e 4) = true) ∨ ((adj m (e 3) (e 4) = true) ∨ ((e 4 = e 1) ∨ ((e 4 = e 2) ∨ (e 4 = e 3))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=14) (r:=.or 5 14) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h5,h14,Function.update]
  have h16 (e : Env n) : Holds (round n 4 m program p) 16 e ↔ ¬ ((adj m (e 1) (e 4) = true) ∨ ((adj m (e 2) (e 4) = true) ∨ ((adj m (e 3) (e 4) = true) ∨ ((e 4 = e 1) ∨ ((e 4 = e 2) ∨ (e 4 = e 3)))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=15) (r:=.not 15) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h15,Function.update]
  have h17 (e : Env n) : Holds (round n 4 m program p) 17 e ↔ ∃ v17 : Fin n, ¬ ((adj m (e 1) (v17) = true) ∨ ((adj m (e 2) (v17) = true) ∨ ((adj m (e 3) (v17) = true) ∨ ((v17 = e 1) ∨ ((v17 = e 2) ∨ (v17 = e 3)))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=16) (r:=.ex 4 16) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h16,Function.update]
  have h18 (e : Env n) : Holds (round n 4 m program p) 18 e ↔ ¬ (∃ v17 : Fin n, ¬ ((adj m (e 1) (v17) = true) ∨ ((adj m (e 2) (v17) = true) ∨ ((adj m (e 3) (v17) = true) ∨ ((v17 = e 1) ∨ ((v17 = e 2) ∨ (v17 = e 3))))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=17) (r:=.not 17) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h17,Function.update]
  have h19 (e : Env n) : Holds (round n 4 m program p) 19 e ↔ adj m (e 1) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=18) (r:=.E 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h20 (e : Env n) : Holds (round n 4 m program p) 20 e ↔ adj m (e 1) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=19) (r:=.E 1 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h21 (e : Env n) : Holds (round n 4 m program p) 21 e ↔ adj m (e 2) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=20) (r:=.E 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h22 (e : Env n) : Holds (round n 4 m program p) 22 e ↔ (adj m (e 2) (e 3) = true) ∧ (¬ (∃ v17 : Fin n, ¬ ((adj m (e 1) (v17) = true) ∨ ((adj m (e 2) (v17) = true) ∨ ((adj m (e 3) (v17) = true) ∨ ((v17 = e 1) ∨ ((v17 = e 2) ∨ (v17 = e 3)))))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=21) (r:=.and 21 18) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h21,h18,Function.update]
  have h23 (e : Env n) : Holds (round n 4 m program p) 23 e ↔ (adj m (e 1) (e 3) = true) ∧ ((adj m (e 2) (e 3) = true) ∧ (¬ (∃ v17 : Fin n, ¬ ((adj m (e 1) (v17) = true) ∨ ((adj m (e 2) (v17) = true) ∨ ((adj m (e 3) (v17) = true) ∨ ((v17 = e 1) ∨ ((v17 = e 2) ∨ (v17 = e 3))))))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=22) (r:=.and 20 22) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h20,h22,Function.update]
  have h24r (e : Env n) : Holds (round n 4 m program p) 24 e ↔ (adj m (e 1) (e 2) = true) ∧ ((adj m (e 1) (e 3) = true) ∧ ((adj m (e 2) (e 3) = true) ∧ (¬ (∃ v17 : Fin n, ¬ ((adj m (e 1) (v17) = true) ∨ ((adj m (e 2) (v17) = true) ∨ ((adj m (e 3) (v17) = true) ∨ ((v17 = e 1) ∨ ((v17 = e 2) ∨ (v17 = e 3)))))))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=23) (r:=.and 19 23) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h23,Function.update]
  have h24 (e : Env n) : Holds (round n 4 m program p) 24 e ↔ Tri m (e 1) (e 2) (e 3) :=
    (h24r e).trans (by simp only [Tri, not_exists, Classical.not_not])
  have h25 (e : Env n) : Holds (round n 4 m program p) 25 e ↔ ∃ v25 : Fin n, Tri m (e 1) (e 2) (v25) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=24) (r:=.ex 3 24) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h24,Function.update]
  have h26 (e : Env n) : Holds (round n 4 m program p) 26 e ↔ ∃ v26 : Fin n, ∃ v25 : Fin n, Tri m (e 1) (v26) (v25) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=25) (r:=.ex 2 25) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h25,Function.update]
  have h27 (e : Env n) : Holds (round n 4 m program p) 27 e ↔ e 1 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=26) (r:=.eq 1 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h28 (e : Env n) : Holds (round n 4 m program p) 28 e ↔ (e 1 = e 2) ∧ (∃ v26 : Fin n, ∃ v25 : Fin n, Tri m (e 1) (v26) (v25)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=27) (r:=.and 27 26) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h27,h26,Function.update]
  have h29r (e : Env n) : Holds (round n 4 m program p) 29 e ↔ ∃ v29 : Fin n, (v29 = e 2) ∧ (∃ v26 : Fin n, ∃ v25 : Fin n, Tri m (v29) (v26) (v25)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=28) (r:=.ex 1 28) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h28,Function.update]
  have h29 (e : Env n) : Holds (round n 4 m program p) 29 e ↔ ∃ y z, Tri m (e 2) y z :=
    (h29r e).trans (exists_eq_left)
  have h30 (e : Env n) : Holds (round n 4 m program p) 30 e ↔ e 2 < e 1 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=29) (r:=.lt 2 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h31 (e : Env n) : Holds (round n 4 m program p) 31 e ↔ (e 2 < e 1) ∧ (∃ y z, Tri m (e 2) y z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=30) (r:=.and 30 29) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h30,h29,Function.update]
  have h32 (e : Env n) : Holds (round n 4 m program p) 32 e ↔ ∃ v32 : Fin n, (v32 < e 1) ∧ (∃ y z, Tri m (v32) y z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=31) (r:=.ex 2 31) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h31,Function.update]
  have h33 (e : Env n) : Holds (round n 4 m program p) 33 e ↔ ¬ (∃ v32 : Fin n, (v32 < e 1) ∧ (∃ y z, Tri m (v32) y z)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=32) (r:=.not 32) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h32,Function.update]
  have h34r (e : Env n) : Holds (round n 4 m program p) 34 e ↔ (∃ v26 : Fin n, ∃ v25 : Fin n, Tri m (e 1) (v26) (v25)) ∧ (¬ (∃ v32 : Fin n, (v32 < e 1) ∧ (∃ y z, Tri m (v32) y z))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=33) (r:=.and 26 33) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h26,h33,Function.update]
  have h34 (e : Env n) : Holds (round n 4 m program p) 34 e ↔ e 1 = a :=
    (h34r e).trans (least_iff ha (e 1))
  have h35 (e : Env n) : Holds (round n 4 m program p) 35 e ↔ (e 1 = a) ∧ (∃ v25 : Fin n, Tri m (e 1) (e 2) (v25)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=34) (r:=.and 34 25) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h34,h25,Function.update]
  have h36r (e : Env n) : Holds (round n 4 m program p) 36 e ↔ ∃ v36 : Fin n, (v36 = a) ∧ (∃ v25 : Fin n, Tri m (v36) (e 2) (v25)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=35) (r:=.ex 1 35) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h35,Function.update]
  have h36 (e : Env n) : Holds (round n 4 m program p) 36 e ↔ ∃ z, Tri m a (e 2) z :=
    (h36r e).trans (exists_eq_left)
  have h37 (e : Env n) : Holds (round n 4 m program p) 37 e ↔ e 2 = e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=36) (r:=.eq 2 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h38 (e : Env n) : Holds (round n 4 m program p) 38 e ↔ (e 2 = e 3) ∧ (∃ z, Tri m a (e 2) z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=37) (r:=.and 37 36) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,h36,Function.update]
  have h39r (e : Env n) : Holds (round n 4 m program p) 39 e ↔ ∃ v39 : Fin n, (v39 = e 3) ∧ (∃ z, Tri m a (v39) z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=38) (r:=.ex 2 38) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h38,Function.update]
  have h39 (e : Env n) : Holds (round n 4 m program p) 39 e ↔ ∃ z, Tri m a (e 3) z :=
    (h39r e).trans (exists_eq_left)
  have h40 (e : Env n) : Holds (round n 4 m program p) 40 e ↔ e 3 < e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=39) (r:=.lt 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h41 (e : Env n) : Holds (round n 4 m program p) 41 e ↔ (e 3 < e 2) ∧ (∃ z, Tri m a (e 3) z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=40) (r:=.and 40 39) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h40,h39,Function.update]
  have h42 (e : Env n) : Holds (round n 4 m program p) 42 e ↔ ∃ v42 : Fin n, (v42 < e 2) ∧ (∃ z, Tri m a (v42) z) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=41) (r:=.ex 3 41) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h41,Function.update]
  have h43 (e : Env n) : Holds (round n 4 m program p) 43 e ↔ ¬ (∃ v42 : Fin n, (v42 < e 2) ∧ (∃ z, Tri m a (v42) z)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=42) (r:=.not 42) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h42,Function.update]
  have h44r (e : Env n) : Holds (round n 4 m program p) 44 e ↔ (∃ z, Tri m a (e 2) z) ∧ (¬ (∃ v42 : Fin n, (v42 < e 2) ∧ (∃ z, Tri m a (v42) z))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=43) (r:=.and 36 43) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h36,h43,Function.update]
  have h44 (e : Env n) : Holds (round n 4 m program p) 44 e ↔ e 2 = b :=
    (h44r e).trans (least_iff hb (e 2))
  have h45 (e : Env n) : Holds (round n 4 m program p) 45 e ↔ (e 2 = b) ∧ (Tri m (e 1) (e 2) (e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=44) (r:=.and 44 24) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h44,h24,Function.update]
  have h46 (e : Env n) : Holds (round n 4 m program p) 46 e ↔ ∃ v46 : Fin n, (v46 = b) ∧ (Tri m (e 1) (v46) (e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=45) (r:=.ex 2 45) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h45,Function.update]
  have h47 (e : Env n) : Holds (round n 4 m program p) 47 e ↔ (e 1 = a) ∧ (∃ v46 : Fin n, (v46 = b) ∧ (Tri m (e 1) (v46) (e 3))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=46) (r:=.and 34 46) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h34,h46,Function.update]
  have h48r (e : Env n) : Holds (round n 4 m program p) 48 e ↔ ∃ v48 : Fin n, (v48 = a) ∧ (∃ v46 : Fin n, (v46 = b) ∧ (Tri m (v48) (v46) (e 3))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=47) (r:=.ex 1 47) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h47,Function.update]
  have h48 (e : Env n) : Holds (round n 4 m program p) 48 e ↔ Tri m a b (e 3) :=
    (h48r e).trans (exists_eq_left.trans exists_eq_left)
  have h49 (e : Env n) : Holds (round n 4 m program p) 49 e ↔ e 3 = e 4 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=48) (r:=.eq 3 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h50 (e : Env n) : Holds (round n 4 m program p) 50 e ↔ (e 3 = e 4) ∧ (Tri m a b (e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=49) (r:=.and 49 48) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h49,h48,Function.update]
  have h51r (e : Env n) : Holds (round n 4 m program p) 51 e ↔ ∃ v51 : Fin n, (v51 = e 4) ∧ (Tri m a b (v51)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=50) (r:=.ex 3 50) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h50,Function.update]
  have h51 (e : Env n) : Holds (round n 4 m program p) 51 e ↔ Tri m a b (e 4) :=
    (h51r e).trans (exists_eq_left)
  have h52 (e : Env n) : Holds (round n 4 m program p) 52 e ↔ e 4 < e 3 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=51) (r:=.lt 4 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h53 (e : Env n) : Holds (round n 4 m program p) 53 e ↔ (e 4 < e 3) ∧ (Tri m a b (e 4)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=52) (r:=.and 52 51) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h52,h51,Function.update]
  have h54 (e : Env n) : Holds (round n 4 m program p) 54 e ↔ ∃ v54 : Fin n, (v54 < e 3) ∧ (Tri m a b (v54)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=53) (r:=.ex 4 53) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h53,Function.update]
  have h55 (e : Env n) : Holds (round n 4 m program p) 55 e ↔ ¬ (∃ v54 : Fin n, (v54 < e 3) ∧ (Tri m a b (v54))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=54) (r:=.not 54) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h54,Function.update]
  have h56r (e : Env n) : Holds (round n 4 m program p) 56 e ↔ (Tri m a b (e 3)) ∧ (¬ (∃ v54 : Fin n, (v54 < e 3) ∧ (Tri m a b (v54)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=55) (r:=.and 48 55) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h48,h55,Function.update]
  have h56 (e : Env n) : Holds (round n 4 m program p) 56 e ↔ e 3 = c :=
    (h56r e).trans (least_iff hc (e 3))
  have h57 (e : Env n) : Holds (round n 4 m program p) 57 e ↔ e 1 = e 4 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=56) (r:=.eq 1 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h58 (e : Env n) : Holds (round n 4 m program p) 58 e ↔ (e 1 = e 4) ∧ (e 1 = a) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=57) (r:=.and 57 34) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h57,h34,Function.update]
  have h59r (e : Env n) : Holds (round n 4 m program p) 59 e ↔ ∃ v59 : Fin n, (v59 = e 4) ∧ (v59 = a) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=58) (r:=.ex 1 58) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h58,Function.update]
  have h59 (e : Env n) : Holds (round n 4 m program p) 59 e ↔ e 4 = a :=
    (h59r e).trans (exists_eq_left)
  have h60 (e : Env n) : Holds (round n 4 m program p) 60 e ↔ e 2 = e 4 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=59) (r:=.eq 2 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h61 (e : Env n) : Holds (round n 4 m program p) 61 e ↔ (e 2 = e 4) ∧ (e 2 = b) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=60) (r:=.and 60 44) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h60,h44,Function.update]
  have h62r (e : Env n) : Holds (round n 4 m program p) 62 e ↔ ∃ v62 : Fin n, (v62 = e 4) ∧ (v62 = b) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=61) (r:=.ex 2 61) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h61,Function.update]
  have h62 (e : Env n) : Holds (round n 4 m program p) 62 e ↔ e 4 = b :=
    (h62r e).trans (exists_eq_left)
  have h63 (e : Env n) : Holds (round n 4 m program p) 63 e ↔ (e 3 = e 4) ∧ (e 3 = c) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=62) (r:=.and 49 56) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h49,h56,Function.update]
  have h64r (e : Env n) : Holds (round n 4 m program p) 64 e ↔ ∃ v64 : Fin n, (v64 = e 4) ∧ (v64 = c) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=63) (r:=.ex 3 63) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h63,Function.update]
  have h64 (e : Env n) : Holds (round n 4 m program p) 64 e ↔ e 4 = c :=
    (h64r e).trans (exists_eq_left)
  have h65 (e : Env n) : Holds (round n 4 m program p) 65 e ↔ (e 4 = b) ∨ (e 4 = c) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=64) (r:=.or 62 64) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h64,Function.update]
  have h66 (e : Env n) : Holds (round n 4 m program p) 66 e ↔ (e 4 = a) ∨ ((e 4 = b) ∨ (e 4 = c)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=65) (r:=.or 59 65) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h59,h65,Function.update]
  have h67 (e : Env n) : Holds (round n 4 m program p) 67 e ↔ adj m (e 4) (e 1) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=66) (r:=.E 4 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h68 (e : Env n) : Holds (round n 4 m program p) 68 e ↔ (e 4 = a) ∧ (adj m (e 4) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=67) (r:=.and 59 67) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h59,h67,Function.update]
  have h69r (e : Env n) : Holds (round n 4 m program p) 69 e ↔ ∃ v69 : Fin n, (v69 = a) ∧ (adj m (v69) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=68) (r:=.ex 4 68) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h68,Function.update]
  have h69 (e : Env n) : Holds (round n 4 m program p) 69 e ↔ adj m a (e 1) = true :=
    (h69r e).trans (exists_eq_left)
  have h70 (e : Env n) : Holds (round n 4 m program p) 70 e ↔ (e 4 = b) ∧ (adj m (e 4) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=69) (r:=.and 62 67) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h67,Function.update]
  have h71r (e : Env n) : Holds (round n 4 m program p) 71 e ↔ ∃ v71 : Fin n, (v71 = b) ∧ (adj m (v71) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=70) (r:=.ex 4 70) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h70,Function.update]
  have h71 (e : Env n) : Holds (round n 4 m program p) 71 e ↔ adj m b (e 1) = true :=
    (h71r e).trans (exists_eq_left)
  have h72 (e : Env n) : Holds (round n 4 m program p) 72 e ↔ (e 4 = c) ∧ (adj m (e 4) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=71) (r:=.and 64 67) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h64,h67,Function.update]
  have h73r (e : Env n) : Holds (round n 4 m program p) 73 e ↔ ∃ v73 : Fin n, (v73 = c) ∧ (adj m (v73) (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=72) (r:=.ex 4 72) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h72,Function.update]
  have h73 (e : Env n) : Holds (round n 4 m program p) 73 e ↔ adj m c (e 1) = true :=
    (h73r e).trans (exists_eq_left)
  have h74 (e : Env n) : Holds (round n 4 m program p) 74 e ↔ ((e 4 = a) ∨ ((e 4 = b) ∨ (e 4 = c))) ∧ (e 4 = e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=73) (r:=.and 66 8) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h66,h8,Function.update]
  have h75r (e : Env n) : Holds (round n 4 m program p) 75 e ↔ ∃ v75 : Fin n, ((v75 = a) ∨ ((v75 = b) ∨ (v75 = c))) ∧ (v75 = e 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=74) (r:=.ex 4 74) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h74,Function.update]
  have h75 (e : Env n) : Holds (round n 4 m program p) 75 e ↔ (e 1 = a) ∨ ((e 1 = b) ∨ (e 1 = c)) :=
    (h75r e).trans (exists_eq_right)
  have h76r (e : Env n) : Holds (round n 4 m program p) 76 e ↔ ¬ ((e 1 = a) ∨ ((e 1 = b) ∨ (e 1 = c))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=75) (r:=.not 75) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h75,Function.update]
  have h76 (e : Env n) : Holds (round n 4 m program p) 76 e ↔ rest a b c (e 1) :=
    (h76r e).trans (by unfold rest; tauto)
  have h77 (e : Env n) : Holds (round n 4 m program p) 77 e ↔ ¬ (adj m a (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=76) (r:=.not 69) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,Function.update]
  have h78 (e : Env n) : Holds (round n 4 m program p) 78 e ↔ ¬ (adj m b (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=77) (r:=.not 71) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,Function.update]
  have h79 (e : Env n) : Holds (round n 4 m program p) 79 e ↔ ¬ (adj m c (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=78) (r:=.not 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h73,Function.update]
  have h77x96 (e : Env n) : Holds (round n 4 m program p) 77 e ↔ col m a b c (e 1) true = some 0 :=
    (h77 e).trans (colT0 m a b c (e 1))
  have h80r (e : Env n) : Holds (round n 4 m program p) 80 e ↔ (adj m a (e 1) = true) ∧ (¬ (adj m b (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=79) (r:=.and 69 78) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,h78,Function.update]
  have h80 (e : Env n) : Holds (round n 4 m program p) 80 e ↔ col m a b c (e 1) true = some 1 :=
    (h80r e).trans (colT1 m a b c (e 1))
  have h81 (e : Env n) : Holds (round n 4 m program p) 81 e ↔ (adj m b (e 1) = true) ∧ (¬ (adj m c (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=80) (r:=.and 71 79) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h79,Function.update]
  have h82r (e : Env n) : Holds (round n 4 m program p) 82 e ↔ (adj m a (e 1) = true) ∧ ((adj m b (e 1) = true) ∧ (¬ (adj m c (e 1) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=81) (r:=.and 69 81) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,h81,Function.update]
  have h82 (e : Env n) : Holds (round n 4 m program p) 82 e ↔ col m a b c (e 1) true = some 2 :=
    (h82r e).trans (colT2 m a b c (e 1))
  have h79x102 (e : Env n) : Holds (round n 4 m program p) 79 e ↔ col m a b c (e 1) false = some 2 :=
    (h79 e).trans (colF2 m a b c (e 1))
  have h83r (e : Env n) : Holds (round n 4 m program p) 83 e ↔ (adj m c (e 1) = true) ∧ (¬ (adj m b (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=82) (r:=.and 73 78) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h73,h78,Function.update]
  have h83 (e : Env n) : Holds (round n 4 m program p) 83 e ↔ col m a b c (e 1) false = some 1 :=
    (h83r e).trans (colF1 m a b c (e 1))
  have h84 (e : Env n) : Holds (round n 4 m program p) 84 e ↔ (adj m b (e 1) = true) ∧ (¬ (adj m a (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=83) (r:=.and 71 77) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h77,Function.update]
  have h85r (e : Env n) : Holds (round n 4 m program p) 85 e ↔ (adj m c (e 1) = true) ∧ ((adj m b (e 1) = true) ∧ (¬ (adj m a (e 1) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=84) (r:=.and 73 84) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h73,h84,Function.update]
  have h85 (e : Env n) : Holds (round n 4 m program p) 85 e ↔ col m a b c (e 1) false = some 0 :=
    (h85r e).trans (colF0 m a b c (e 1))
  have h86 (e : Env n) : Holds (round n 4 m program p) 86 e ↔ (adj m b (e 1) = true) ∧ (adj m c (e 1) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=85) (r:=.and 71 73) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h71,h73,Function.update]
  have h87r (e : Env n) : Holds (round n 4 m program p) 87 e ↔ (adj m a (e 1) = true) ∧ ((adj m b (e 1) = true) ∧ (adj m c (e 1) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=86) (r:=.and 69 86) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h69,h86,Function.update]
  have h87 (e : Env n) : Holds (round n 4 m program p) 87 e ↔ dead m a b c (e 1) :=
    (h87r e).trans (Iff.rfl)
  have h88 (e : Env n) : Holds (round n 4 m program p) 88 e ↔ adj m (e 4) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=87) (r:=.E 4 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h89 (e : Env n) : Holds (round n 4 m program p) 89 e ↔ (e 4 = a) ∧ (adj m (e 4) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=88) (r:=.and 59 88) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h59,h88,Function.update]
  have h90r (e : Env n) : Holds (round n 4 m program p) 90 e ↔ ∃ v90 : Fin n, (v90 = a) ∧ (adj m (v90) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=89) (r:=.ex 4 89) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h89,Function.update]
  have h90 (e : Env n) : Holds (round n 4 m program p) 90 e ↔ adj m a (e 2) = true :=
    (h90r e).trans (exists_eq_left)
  have h91 (e : Env n) : Holds (round n 4 m program p) 91 e ↔ (e 4 = b) ∧ (adj m (e 4) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=90) (r:=.and 62 88) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h88,Function.update]
  have h92r (e : Env n) : Holds (round n 4 m program p) 92 e ↔ ∃ v92 : Fin n, (v92 = b) ∧ (adj m (v92) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=91) (r:=.ex 4 91) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h91,Function.update]
  have h92 (e : Env n) : Holds (round n 4 m program p) 92 e ↔ adj m b (e 2) = true :=
    (h92r e).trans (exists_eq_left)
  have h93 (e : Env n) : Holds (round n 4 m program p) 93 e ↔ (e 4 = c) ∧ (adj m (e 4) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=92) (r:=.and 64 88) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h64,h88,Function.update]
  have h94r (e : Env n) : Holds (round n 4 m program p) 94 e ↔ ∃ v94 : Fin n, (v94 = c) ∧ (adj m (v94) (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=93) (r:=.ex 4 93) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h93,Function.update]
  have h94 (e : Env n) : Holds (round n 4 m program p) 94 e ↔ adj m c (e 2) = true :=
    (h94r e).trans (exists_eq_left)
  have h95 (e : Env n) : Holds (round n 4 m program p) 95 e ↔ ((e 4 = a) ∨ ((e 4 = b) ∨ (e 4 = c))) ∧ (e 4 = e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=94) (r:=.and 66 9) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h66,h9,Function.update]
  have h96r (e : Env n) : Holds (round n 4 m program p) 96 e ↔ ∃ v96 : Fin n, ((v96 = a) ∨ ((v96 = b) ∨ (v96 = c))) ∧ (v96 = e 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=95) (r:=.ex 4 95) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h95,Function.update]
  have h96 (e : Env n) : Holds (round n 4 m program p) 96 e ↔ (e 2 = a) ∨ ((e 2 = b) ∨ (e 2 = c)) :=
    (h96r e).trans (exists_eq_right)
  have h97r (e : Env n) : Holds (round n 4 m program p) 97 e ↔ ¬ ((e 2 = a) ∨ ((e 2 = b) ∨ (e 2 = c))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=96) (r:=.not 96) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h96,Function.update]
  have h97 (e : Env n) : Holds (round n 4 m program p) 97 e ↔ rest a b c (e 2) :=
    (h97r e).trans (by unfold rest; tauto)
  have h98 (e : Env n) : Holds (round n 4 m program p) 98 e ↔ ¬ (adj m a (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=97) (r:=.not 90) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h90,Function.update]
  have h99 (e : Env n) : Holds (round n 4 m program p) 99 e ↔ ¬ (adj m b (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=98) (r:=.not 92) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h92,Function.update]
  have h100 (e : Env n) : Holds (round n 4 m program p) 100 e ↔ ¬ (adj m c (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=99) (r:=.not 94) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h94,Function.update]
  have h98x129 (e : Env n) : Holds (round n 4 m program p) 98 e ↔ col m a b c (e 2) true = some 0 :=
    (h98 e).trans (colT0 m a b c (e 2))
  have h101r (e : Env n) : Holds (round n 4 m program p) 101 e ↔ (adj m a (e 2) = true) ∧ (¬ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=100) (r:=.and 90 99) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h90,h99,Function.update]
  have h101 (e : Env n) : Holds (round n 4 m program p) 101 e ↔ col m a b c (e 2) true = some 1 :=
    (h101r e).trans (colT1 m a b c (e 2))
  have h102 (e : Env n) : Holds (round n 4 m program p) 102 e ↔ (adj m b (e 2) = true) ∧ (¬ (adj m c (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=101) (r:=.and 92 100) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h92,h100,Function.update]
  have h103r (e : Env n) : Holds (round n 4 m program p) 103 e ↔ (adj m a (e 2) = true) ∧ ((adj m b (e 2) = true) ∧ (¬ (adj m c (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=102) (r:=.and 90 102) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h90,h102,Function.update]
  have h103 (e : Env n) : Holds (round n 4 m program p) 103 e ↔ col m a b c (e 2) true = some 2 :=
    (h103r e).trans (colT2 m a b c (e 2))
  have h100x135 (e : Env n) : Holds (round n 4 m program p) 100 e ↔ col m a b c (e 2) false = some 2 :=
    (h100 e).trans (colF2 m a b c (e 2))
  have h104r (e : Env n) : Holds (round n 4 m program p) 104 e ↔ (adj m c (e 2) = true) ∧ (¬ (adj m b (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=103) (r:=.and 94 99) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h94,h99,Function.update]
  have h104 (e : Env n) : Holds (round n 4 m program p) 104 e ↔ col m a b c (e 2) false = some 1 :=
    (h104r e).trans (colF1 m a b c (e 2))
  have h105 (e : Env n) : Holds (round n 4 m program p) 105 e ↔ (adj m b (e 2) = true) ∧ (¬ (adj m a (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=104) (r:=.and 92 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h92,h98,Function.update]
  have h106r (e : Env n) : Holds (round n 4 m program p) 106 e ↔ (adj m c (e 2) = true) ∧ ((adj m b (e 2) = true) ∧ (¬ (adj m a (e 2) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=105) (r:=.and 94 105) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h94,h105,Function.update]
  have h106 (e : Env n) : Holds (round n 4 m program p) 106 e ↔ col m a b c (e 2) false = some 0 :=
    (h106r e).trans (colF0 m a b c (e 2))
  have h107 (e : Env n) : Holds (round n 4 m program p) 107 e ↔ (adj m b (e 2) = true) ∧ (adj m c (e 2) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=106) (r:=.and 92 94) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h92,h94,Function.update]
  have h108r (e : Env n) : Holds (round n 4 m program p) 108 e ↔ (adj m a (e 2) = true) ∧ ((adj m b (e 2) = true) ∧ (adj m c (e 2) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=107) (r:=.and 90 107) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h90,h107,Function.update]
  have h108 (e : Env n) : Holds (round n 4 m program p) 108 e ↔ dead m a b c (e 2) :=
    (h108r e).trans (Iff.rfl)
  have h109 (e : Env n) : Holds (round n 4 m program p) 109 e ↔ adj m (e 4) (e 3) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=108) (r:=.E 4 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h110 (e : Env n) : Holds (round n 4 m program p) 110 e ↔ (e 4 = a) ∧ (adj m (e 4) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=109) (r:=.and 59 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h59,h109,Function.update]
  have h111r (e : Env n) : Holds (round n 4 m program p) 111 e ↔ ∃ v111 : Fin n, (v111 = a) ∧ (adj m (v111) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=110) (r:=.ex 4 110) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h110,Function.update]
  have h111 (e : Env n) : Holds (round n 4 m program p) 111 e ↔ adj m a (e 3) = true :=
    (h111r e).trans (exists_eq_left)
  have h112 (e : Env n) : Holds (round n 4 m program p) 112 e ↔ (e 4 = b) ∧ (adj m (e 4) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=111) (r:=.and 62 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h62,h109,Function.update]
  have h113r (e : Env n) : Holds (round n 4 m program p) 113 e ↔ ∃ v113 : Fin n, (v113 = b) ∧ (adj m (v113) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=112) (r:=.ex 4 112) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h112,Function.update]
  have h113 (e : Env n) : Holds (round n 4 m program p) 113 e ↔ adj m b (e 3) = true :=
    (h113r e).trans (exists_eq_left)
  have h114 (e : Env n) : Holds (round n 4 m program p) 114 e ↔ (e 4 = c) ∧ (adj m (e 4) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=113) (r:=.and 64 109) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h64,h109,Function.update]
  have h115r (e : Env n) : Holds (round n 4 m program p) 115 e ↔ ∃ v115 : Fin n, (v115 = c) ∧ (adj m (v115) (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=114) (r:=.ex 4 114) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h114,Function.update]
  have h115 (e : Env n) : Holds (round n 4 m program p) 115 e ↔ adj m c (e 3) = true :=
    (h115r e).trans (exists_eq_left)
  have h116 (e : Env n) : Holds (round n 4 m program p) 116 e ↔ ((e 4 = a) ∨ ((e 4 = b) ∨ (e 4 = c))) ∧ (e 4 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=115) (r:=.and 66 10) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h66,h10,Function.update]
  have h117r (e : Env n) : Holds (round n 4 m program p) 117 e ↔ ∃ v117 : Fin n, ((v117 = a) ∨ ((v117 = b) ∨ (v117 = c))) ∧ (v117 = e 3) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=116) (r:=.ex 4 116) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h116,Function.update]
  have h117 (e : Env n) : Holds (round n 4 m program p) 117 e ↔ (e 3 = a) ∨ ((e 3 = b) ∨ (e 3 = c)) :=
    (h117r e).trans (exists_eq_right)
  have h118r (e : Env n) : Holds (round n 4 m program p) 118 e ↔ ¬ ((e 3 = a) ∨ ((e 3 = b) ∨ (e 3 = c))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=117) (r:=.not 117) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h117,Function.update]
  have h118 (e : Env n) : Holds (round n 4 m program p) 118 e ↔ rest a b c (e 3) :=
    (h118r e).trans (by unfold rest; tauto)
  have h119 (e : Env n) : Holds (round n 4 m program p) 119 e ↔ ¬ (adj m a (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=118) (r:=.not 111) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h111,Function.update]
  have h120 (e : Env n) : Holds (round n 4 m program p) 120 e ↔ ¬ (adj m b (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=119) (r:=.not 113) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h113,Function.update]
  have h121 (e : Env n) : Holds (round n 4 m program p) 121 e ↔ ¬ (adj m c (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=120) (r:=.not 115) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,Function.update]
  have h119x162 (e : Env n) : Holds (round n 4 m program p) 119 e ↔ col m a b c (e 3) true = some 0 :=
    (h119 e).trans (colT0 m a b c (e 3))
  have h122r (e : Env n) : Holds (round n 4 m program p) 122 e ↔ (adj m a (e 3) = true) ∧ (¬ (adj m b (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=121) (r:=.and 111 120) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h111,h120,Function.update]
  have h122 (e : Env n) : Holds (round n 4 m program p) 122 e ↔ col m a b c (e 3) true = some 1 :=
    (h122r e).trans (colT1 m a b c (e 3))
  have h123 (e : Env n) : Holds (round n 4 m program p) 123 e ↔ (adj m b (e 3) = true) ∧ (¬ (adj m c (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=122) (r:=.and 113 121) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h113,h121,Function.update]
  have h124r (e : Env n) : Holds (round n 4 m program p) 124 e ↔ (adj m a (e 3) = true) ∧ ((adj m b (e 3) = true) ∧ (¬ (adj m c (e 3) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=123) (r:=.and 111 123) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h111,h123,Function.update]
  have h124 (e : Env n) : Holds (round n 4 m program p) 124 e ↔ col m a b c (e 3) true = some 2 :=
    (h124r e).trans (colT2 m a b c (e 3))
  have h121x168 (e : Env n) : Holds (round n 4 m program p) 121 e ↔ col m a b c (e 3) false = some 2 :=
    (h121 e).trans (colF2 m a b c (e 3))
  have h125r (e : Env n) : Holds (round n 4 m program p) 125 e ↔ (adj m c (e 3) = true) ∧ (¬ (adj m b (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=124) (r:=.and 115 120) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,h120,Function.update]
  have h125 (e : Env n) : Holds (round n 4 m program p) 125 e ↔ col m a b c (e 3) false = some 1 :=
    (h125r e).trans (colF1 m a b c (e 3))
  have h126 (e : Env n) : Holds (round n 4 m program p) 126 e ↔ (adj m b (e 3) = true) ∧ (¬ (adj m a (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=125) (r:=.and 113 119) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h113,h119,Function.update]
  have h127r (e : Env n) : Holds (round n 4 m program p) 127 e ↔ (adj m c (e 3) = true) ∧ ((adj m b (e 3) = true) ∧ (¬ (adj m a (e 3) = true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=126) (r:=.and 115 126) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h115,h126,Function.update]
  have h127 (e : Env n) : Holds (round n 4 m program p) 127 e ↔ col m a b c (e 3) false = some 0 :=
    (h127r e).trans (colF0 m a b c (e 3))
  have h128 (e : Env n) : Holds (round n 4 m program p) 128 e ↔ (adj m b (e 3) = true) ∧ (adj m c (e 3) = true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=127) (r:=.and 113 115) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h113,h115,Function.update]
  have h129r (e : Env n) : Holds (round n 4 m program p) 129 e ↔ (adj m a (e 3) = true) ∧ ((adj m b (e 3) = true) ∧ (adj m c (e 3) = true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=128) (r:=.and 111 128) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h111,h128,Function.update]
  have h129 (e : Env n) : Holds (round n 4 m program p) 129 e ↔ dead m a b c (e 3) :=
    (h129r e).trans (Iff.rfl)
  have h130 (e : Env n) : Holds (round n 4 m program p) 130 e ↔ (col m a b c (e 1) false = some 0) ∧ (col m a b c (e 2) true = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=129) (r:=.and 85 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h85,h98x129,Function.update]
  have h131 (e : Env n) : Holds (round n 4 m program p) 131 e ↔ (col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) true = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=130) (r:=.and 83 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h83,h101,Function.update]
  have h132 (e : Env n) : Holds (round n 4 m program p) 132 e ↔ (col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) true = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=131) (r:=.and 79 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h79x102,h103,Function.update]
  have h133 (e : Env n) : Holds (round n 4 m program p) 133 e ↔ ((col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) true = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=132) (r:=.or 131 132) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h131,h132,Function.update]
  have h134 (e : Env n) : Holds (round n 4 m program p) 134 e ↔ ((col m a b c (e 1) false = some 0) ∧ (col m a b c (e 2) true = some 0)) ∨ (((col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) true = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=133) (r:=.or 130 133) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h130,h133,Function.update]
  have h134x182 (e : Env n) : Holds (round n 4 m program p) 134 e ↔ conf m a b c (e 1) false (e 2) true :=
    (h134 e).trans (Iff.rfl)
  have h135 (e : Env n) : Holds (round n 4 m program p) 135 e ↔ (adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=134) (r:=.and 19 134) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h134x182,Function.update]
  have h136 (e : Env n) : Holds (round n 4 m program p) 136 e ↔ (rest a b c (e 2)) ∧ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=135) (r:=.and 97 135) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h135,Function.update]
  have h137r (e : Env n) : Holds (round n 4 m program p) 137 e ↔ (rest a b c (e 1)) ∧ ((rest a b c (e 2)) ∧ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=136) (r:=.and 76 136) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h76,h136,Function.update]
  have h137 (e : Env n) : Holds (round n 4 m program p) 137 e ↔ step m a b c (e 1,false) (e 2,false) :=
    (h137r e).trans (by simp [step])
  have h138 (e : Env n) : Holds (round n 4 m program p) 138 e ↔ (col m a b c (e 1) false = some 0) ∧ (col m a b c (e 2) false = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=137) (r:=.and 85 106) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h85,h106,Function.update]
  have h139 (e : Env n) : Holds (round n 4 m program p) 139 e ↔ (col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) false = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=138) (r:=.and 83 104) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h83,h104,Function.update]
  have h140 (e : Env n) : Holds (round n 4 m program p) 140 e ↔ (col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) false = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=139) (r:=.and 79 100) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h79x102,h100x135,Function.update]
  have h141 (e : Env n) : Holds (round n 4 m program p) 141 e ↔ ((col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) false = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=140) (r:=.or 139 140) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h139,h140,Function.update]
  have h142 (e : Env n) : Holds (round n 4 m program p) 142 e ↔ ((col m a b c (e 1) false = some 0) ∧ (col m a b c (e 2) false = some 0)) ∨ (((col m a b c (e 1) false = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 1) false = some 2) ∧ (col m a b c (e 2) false = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=141) (r:=.or 138 141) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h138,h141,Function.update]
  have h142x192 (e : Env n) : Holds (round n 4 m program p) 142 e ↔ conf m a b c (e 1) false (e 2) false :=
    (h142 e).trans (Iff.rfl)
  have h143 (e : Env n) : Holds (round n 4 m program p) 143 e ↔ (adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=142) (r:=.and 19 142) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h142x192,Function.update]
  have h144 (e : Env n) : Holds (round n 4 m program p) 144 e ↔ (e 1 = e 2) ∧ (dead m a b c (e 1)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=143) (r:=.and 27 87) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h27,h87,Function.update]
  have h145 (e : Env n) : Holds (round n 4 m program p) 145 e ↔ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) false)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=144) (r:=.or 143 144) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h143,h144,Function.update]
  have h146 (e : Env n) : Holds (round n 4 m program p) 146 e ↔ (rest a b c (e 2)) ∧ (((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) false)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=145) (r:=.and 97 145) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h145,Function.update]
  have h147r (e : Env n) : Holds (round n 4 m program p) 147 e ↔ (rest a b c (e 1)) ∧ ((rest a b c (e 2)) ∧ (((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) false (e 2) false)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=146) (r:=.and 76 146) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h76,h146,Function.update]
  have h147 (e : Env n) : Holds (round n 4 m program p) 147 e ↔ step m a b c (e 1,false) (e 2,true) :=
    (h147r e).trans (by simp [step])
  have h148 (e : Env n) : Holds (round n 4 m program p) 148 e ↔ (col m a b c (e 1) true = some 0) ∧ (col m a b c (e 2) true = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=147) (r:=.and 77 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h77x96,h98x129,Function.update]
  have h149 (e : Env n) : Holds (round n 4 m program p) 149 e ↔ (col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) true = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=148) (r:=.and 80 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h80,h101,Function.update]
  have h150 (e : Env n) : Holds (round n 4 m program p) 150 e ↔ (col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) true = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=149) (r:=.and 82 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h82,h103,Function.update]
  have h151 (e : Env n) : Holds (round n 4 m program p) 151 e ↔ ((col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) true = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=150) (r:=.or 149 150) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h149,h150,Function.update]
  have h152 (e : Env n) : Holds (round n 4 m program p) 152 e ↔ ((col m a b c (e 1) true = some 0) ∧ (col m a b c (e 2) true = some 0)) ∨ (((col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) true = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=151) (r:=.or 148 151) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h148,h151,Function.update]
  have h152x204 (e : Env n) : Holds (round n 4 m program p) 152 e ↔ conf m a b c (e 1) true (e 2) true :=
    (h152 e).trans (Iff.rfl)
  have h153 (e : Env n) : Holds (round n 4 m program p) 153 e ↔ (adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=152) (r:=.and 19 152) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h152x204,Function.update]
  have h154 (e : Env n) : Holds (round n 4 m program p) 154 e ↔ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) true)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=153) (r:=.or 153 144) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h153,h144,Function.update]
  have h155 (e : Env n) : Holds (round n 4 m program p) 155 e ↔ (rest a b c (e 2)) ∧ (((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) true)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=154) (r:=.and 97 154) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h154,Function.update]
  have h156r (e : Env n) : Holds (round n 4 m program p) 156 e ↔ (rest a b c (e 1)) ∧ ((rest a b c (e 2)) ∧ (((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) true)) ∨ ((e 1 = e 2) ∧ (dead m a b c (e 1))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=155) (r:=.and 76 155) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h76,h155,Function.update]
  have h156 (e : Env n) : Holds (round n 4 m program p) 156 e ↔ step m a b c (e 1,true) (e 2,false) :=
    (h156r e).trans (by simp [step])
  have h157 (e : Env n) : Holds (round n 4 m program p) 157 e ↔ (col m a b c (e 1) true = some 0) ∧ (col m a b c (e 2) false = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=156) (r:=.and 77 106) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h77x96,h106,Function.update]
  have h158 (e : Env n) : Holds (round n 4 m program p) 158 e ↔ (col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) false = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=157) (r:=.and 80 104) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h80,h104,Function.update]
  have h159 (e : Env n) : Holds (round n 4 m program p) 159 e ↔ (col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) false = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=158) (r:=.and 82 100) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h82,h100x135,Function.update]
  have h160 (e : Env n) : Holds (round n 4 m program p) 160 e ↔ ((col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) false = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=159) (r:=.or 158 159) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h158,h159,Function.update]
  have h161 (e : Env n) : Holds (round n 4 m program p) 161 e ↔ ((col m a b c (e 1) true = some 0) ∧ (col m a b c (e 2) false = some 0)) ∨ (((col m a b c (e 1) true = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 1) true = some 2) ∧ (col m a b c (e 2) false = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=160) (r:=.or 157 160) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h157,h160,Function.update]
  have h161x215 (e : Env n) : Holds (round n 4 m program p) 161 e ↔ conf m a b c (e 1) true (e 2) false :=
    (h161 e).trans (Iff.rfl)
  have h162 (e : Env n) : Holds (round n 4 m program p) 162 e ↔ (adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=161) (r:=.and 19 161) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h19,h161x215,Function.update]
  have h163 (e : Env n) : Holds (round n 4 m program p) 163 e ↔ (rest a b c (e 2)) ∧ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=162) (r:=.and 97 162) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h162,Function.update]
  have h164r (e : Env n) : Holds (round n 4 m program p) 164 e ↔ (rest a b c (e 1)) ∧ ((rest a b c (e 2)) ∧ ((adj m (e 1) (e 2) = true) ∧ (conf m a b c (e 1) true (e 2) false))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=163) (r:=.and 76 163) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h76,h163,Function.update]
  have h164 (e : Env n) : Holds (round n 4 m program p) 164 e ↔ step m a b c (e 1,true) (e 2,true) :=
    (h164r e).trans (by simp [step])
  have h165 (e : Env n) : Holds (round n 4 m program p) 165 e ↔ (col m a b c (e 3) false = some 0) ∧ (col m a b c (e 2) true = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=164) (r:=.and 127 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h127,h98x129,Function.update]
  have h166 (e : Env n) : Holds (round n 4 m program p) 166 e ↔ (col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) true = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=165) (r:=.and 125 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h125,h101,Function.update]
  have h167 (e : Env n) : Holds (round n 4 m program p) 167 e ↔ (col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) true = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=166) (r:=.and 121 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h121x168,h103,Function.update]
  have h168 (e : Env n) : Holds (round n 4 m program p) 168 e ↔ ((col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) true = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=167) (r:=.or 166 167) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h166,h167,Function.update]
  have h169 (e : Env n) : Holds (round n 4 m program p) 169 e ↔ ((col m a b c (e 3) false = some 0) ∧ (col m a b c (e 2) true = some 0)) ∨ (((col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) true = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=168) (r:=.or 165 168) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h165,h168,Function.update]
  have h169x225 (e : Env n) : Holds (round n 4 m program p) 169 e ↔ conf m a b c (e 3) false (e 2) true :=
    (h169 e).trans (Iff.rfl)
  have h170 (e : Env n) : Holds (round n 4 m program p) 170 e ↔ adj m (e 3) (e 2) = true := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=169) (r:=.E 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h171 (e : Env n) : Holds (round n 4 m program p) 171 e ↔ (adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=170) (r:=.and 170 169) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h170,h169x225,Function.update]
  have h172 (e : Env n) : Holds (round n 4 m program p) 172 e ↔ (rest a b c (e 2)) ∧ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=171) (r:=.and 97 171) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h171,Function.update]
  have h173r (e : Env n) : Holds (round n 4 m program p) 173 e ↔ (rest a b c (e 3)) ∧ ((rest a b c (e 2)) ∧ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=172) (r:=.and 118 172) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h118,h172,Function.update]
  have h173 (e : Env n) : Holds (round n 4 m program p) 173 e ↔ step m a b c (e 3,false) (e 2,false) :=
    (h173r e).trans (by simp [step])
  have h174 (e : Env n) : Holds (round n 4 m program p) 174 e ↔ (col m a b c (e 3) false = some 0) ∧ (col m a b c (e 2) false = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=173) (r:=.and 127 106) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h127,h106,Function.update]
  have h175 (e : Env n) : Holds (round n 4 m program p) 175 e ↔ (col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) false = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=174) (r:=.and 125 104) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h125,h104,Function.update]
  have h176 (e : Env n) : Holds (round n 4 m program p) 176 e ↔ (col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) false = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=175) (r:=.and 121 100) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h121x168,h100x135,Function.update]
  have h177 (e : Env n) : Holds (round n 4 m program p) 177 e ↔ ((col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) false = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=176) (r:=.or 175 176) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h175,h176,Function.update]
  have h178 (e : Env n) : Holds (round n 4 m program p) 178 e ↔ ((col m a b c (e 3) false = some 0) ∧ (col m a b c (e 2) false = some 0)) ∨ (((col m a b c (e 3) false = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 3) false = some 2) ∧ (col m a b c (e 2) false = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=177) (r:=.or 174 177) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h174,h177,Function.update]
  have h178x236 (e : Env n) : Holds (round n 4 m program p) 178 e ↔ conf m a b c (e 3) false (e 2) false :=
    (h178 e).trans (Iff.rfl)
  have h179 (e : Env n) : Holds (round n 4 m program p) 179 e ↔ (adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=178) (r:=.and 170 178) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h170,h178x236,Function.update]
  have h180 (e : Env n) : Holds (round n 4 m program p) 180 e ↔ e 3 = e 2 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=179) (r:=.eq 3 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h181 (e : Env n) : Holds (round n 4 m program p) 181 e ↔ (e 3 = e 2) ∧ (dead m a b c (e 3)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=180) (r:=.and 180 129) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h180,h129,Function.update]
  have h182 (e : Env n) : Holds (round n 4 m program p) 182 e ↔ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) false)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=181) (r:=.or 179 181) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h179,h181,Function.update]
  have h183 (e : Env n) : Holds (round n 4 m program p) 183 e ↔ (rest a b c (e 2)) ∧ (((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) false)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=182) (r:=.and 97 182) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h182,Function.update]
  have h184r (e : Env n) : Holds (round n 4 m program p) 184 e ↔ (rest a b c (e 3)) ∧ ((rest a b c (e 2)) ∧ (((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) false (e 2) false)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=183) (r:=.and 118 183) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h118,h183,Function.update]
  have h184 (e : Env n) : Holds (round n 4 m program p) 184 e ↔ step m a b c (e 3,false) (e 2,true) :=
    (h184r e).trans (by simp [step])
  have h185 (e : Env n) : Holds (round n 4 m program p) 185 e ↔ (col m a b c (e 3) true = some 0) ∧ (col m a b c (e 2) true = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=184) (r:=.and 119 98) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h119x162,h98x129,Function.update]
  have h186 (e : Env n) : Holds (round n 4 m program p) 186 e ↔ (col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) true = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=185) (r:=.and 122 101) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h122,h101,Function.update]
  have h187 (e : Env n) : Holds (round n 4 m program p) 187 e ↔ (col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) true = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=186) (r:=.and 124 103) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h124,h103,Function.update]
  have h188 (e : Env n) : Holds (round n 4 m program p) 188 e ↔ ((col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) true = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=187) (r:=.or 186 187) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h186,h187,Function.update]
  have h189 (e : Env n) : Holds (round n 4 m program p) 189 e ↔ ((col m a b c (e 3) true = some 0) ∧ (col m a b c (e 2) true = some 0)) ∨ (((col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) true = some 1)) ∨ ((col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) true = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=188) (r:=.or 185 188) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h185,h188,Function.update]
  have h189x249 (e : Env n) : Holds (round n 4 m program p) 189 e ↔ conf m a b c (e 3) true (e 2) true :=
    (h189 e).trans (Iff.rfl)
  have h190 (e : Env n) : Holds (round n 4 m program p) 190 e ↔ (adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) true) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=189) (r:=.and 170 189) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h170,h189x249,Function.update]
  have h191 (e : Env n) : Holds (round n 4 m program p) 191 e ↔ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) true)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=190) (r:=.or 190 181) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h190,h181,Function.update]
  have h192 (e : Env n) : Holds (round n 4 m program p) 192 e ↔ (rest a b c (e 2)) ∧ (((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) true)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=191) (r:=.and 97 191) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h191,Function.update]
  have h193r (e : Env n) : Holds (round n 4 m program p) 193 e ↔ (rest a b c (e 3)) ∧ ((rest a b c (e 2)) ∧ (((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) true)) ∨ ((e 3 = e 2) ∧ (dead m a b c (e 3))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=192) (r:=.and 118 192) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h118,h192,Function.update]
  have h193 (e : Env n) : Holds (round n 4 m program p) 193 e ↔ step m a b c (e 3,true) (e 2,false) :=
    (h193r e).trans (by simp [step])
  have h194 (e : Env n) : Holds (round n 4 m program p) 194 e ↔ (col m a b c (e 3) true = some 0) ∧ (col m a b c (e 2) false = some 0) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=193) (r:=.and 119 106) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h119x162,h106,Function.update]
  have h195 (e : Env n) : Holds (round n 4 m program p) 195 e ↔ (col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) false = some 1) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=194) (r:=.and 122 104) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h122,h104,Function.update]
  have h196 (e : Env n) : Holds (round n 4 m program p) 196 e ↔ (col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) false = some 2) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=195) (r:=.and 124 100) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h124,h100x135,Function.update]
  have h197 (e : Env n) : Holds (round n 4 m program p) 197 e ↔ ((col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) false = some 2)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=196) (r:=.or 195 196) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h195,h196,Function.update]
  have h198 (e : Env n) : Holds (round n 4 m program p) 198 e ↔ ((col m a b c (e 3) true = some 0) ∧ (col m a b c (e 2) false = some 0)) ∨ (((col m a b c (e 3) true = some 1) ∧ (col m a b c (e 2) false = some 1)) ∨ ((col m a b c (e 3) true = some 2) ∧ (col m a b c (e 2) false = some 2))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=197) (r:=.or 194 197) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h194,h197,Function.update]
  have h198x260 (e : Env n) : Holds (round n 4 m program p) 198 e ↔ conf m a b c (e 3) true (e 2) false :=
    (h198 e).trans (Iff.rfl)
  have h199 (e : Env n) : Holds (round n 4 m program p) 199 e ↔ (adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) false) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=198) (r:=.and 170 198) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h170,h198x260,Function.update]
  have h200 (e : Env n) : Holds (round n 4 m program p) 200 e ↔ (rest a b c (e 2)) ∧ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=199) (r:=.and 97 199) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h97,h199,Function.update]
  have h201r (e : Env n) : Holds (round n 4 m program p) 201 e ↔ (rest a b c (e 3)) ∧ ((rest a b c (e 2)) ∧ ((adj m (e 3) (e 2) = true) ∧ (conf m a b c (e 3) true (e 2) false))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=200) (r:=.and 118 200) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h118,h200,Function.update]
  have h201 (e : Env n) : Holds (round n 4 m program p) 201 e ↔ step m a b c (e 3,true) (e 2,true) :=
    (h201r e).trans (by simp [step])
  have h202 (e : Env n) : Holds (round n 4 m program p) 202 e ↔ (e 2 = e 3) ∧ (reach (step m a b c) k (e 1,false) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=201) (r:=.and 37 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,h1,Function.update]
  have h203r (e : Env n) : Holds (round n 4 m program p) 203 e ↔ ∃ v203 : Fin n, (v203 = e 3) ∧ (reach (step m a b c) k (e 1,false) (v203,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=202) (r:=.ex 2 202) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h202,Function.update]
  have h203 (e : Env n) : Holds (round n 4 m program p) 203 e ↔ reach (step m a b c) k (e 1,false) (e 3,false) :=
    (h203r e).trans (exists_eq_left)
  have h204 (e : Env n) : Holds (round n 4 m program p) 204 e ↔ (e 2 = e 3) ∧ (reach (step m a b c) k (e 1,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=203) (r:=.and 37 2) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,h2,Function.update]
  have h205r (e : Env n) : Holds (round n 4 m program p) 205 e ↔ ∃ v205 : Fin n, (v205 = e 3) ∧ (reach (step m a b c) k (e 1,false) (v205,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=204) (r:=.ex 2 204) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h204,Function.update]
  have h205 (e : Env n) : Holds (round n 4 m program p) 205 e ↔ reach (step m a b c) k (e 1,false) (e 3,true) :=
    (h205r e).trans (exists_eq_left)
  have h206 (e : Env n) : Holds (round n 4 m program p) 206 e ↔ (e 2 = e 3) ∧ (reach (step m a b c) k (e 1,true) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=205) (r:=.and 37 3) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,h3,Function.update]
  have h207r (e : Env n) : Holds (round n 4 m program p) 207 e ↔ ∃ v207 : Fin n, (v207 = e 3) ∧ (reach (step m a b c) k (e 1,true) (v207,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=206) (r:=.ex 2 206) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h206,Function.update]
  have h207 (e : Env n) : Holds (round n 4 m program p) 207 e ↔ reach (step m a b c) k (e 1,true) (e 3,false) :=
    (h207r e).trans (exists_eq_left)
  have h208 (e : Env n) : Holds (round n 4 m program p) 208 e ↔ (e 2 = e 3) ∧ (reach (step m a b c) k (e 1,true) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=207) (r:=.and 37 4) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h37,h4,Function.update]
  have h209r (e : Env n) : Holds (round n 4 m program p) 209 e ↔ ∃ v209 : Fin n, (v209 = e 3) ∧ (reach (step m a b c) k (e 1,true) (v209,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=208) (r:=.ex 2 208) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h208,Function.update]
  have h209 (e : Env n) : Holds (round n 4 m program p) 209 e ↔ reach (step m a b c) k (e 1,true) (e 3,true) :=
    (h209r e).trans (exists_eq_left)
  have h210 (e : Env n) : Holds (round n 4 m program p) 210 e ↔ (reach (step m a b c) k (e 1,false) (e 3,true)) ∧ (step m a b c (e 3,true) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=209) (r:=.and 205 193) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h205,h193,Function.update]
  have h211 (e : Env n) : Holds (round n 4 m program p) 211 e ↔ ∃ v211 : Fin n, (reach (step m a b c) k (e 1,false) (v211,true)) ∧ (step m a b c (v211,true) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=210) (r:=.ex 3 210) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h210,Function.update]
  have h212 (e : Env n) : Holds (round n 4 m program p) 212 e ↔ (reach (step m a b c) k (e 1,false) (e 3,false)) ∧ (step m a b c (e 3,false) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=211) (r:=.and 203 173) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h203,h173,Function.update]
  have h213 (e : Env n) : Holds (round n 4 m program p) 213 e ↔ ∃ v213 : Fin n, (reach (step m a b c) k (e 1,false) (v213,false)) ∧ (step m a b c (v213,false) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=212) (r:=.ex 3 212) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h212,Function.update]
  have h214 (e : Env n) : Holds (round n 4 m program p) 214 e ↔ (∃ v211 : Fin n, (reach (step m a b c) k (e 1,false) (v211,true)) ∧ (step m a b c (v211,true) (e 2,false))) ∨ (∃ v213 : Fin n, (reach (step m a b c) k (e 1,false) (v213,false)) ∧ (step m a b c (v213,false) (e 2,false))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=213) (r:=.or 211 213) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h211,h213,Function.update]
  have h215 (e : Env n) : Holds (round n 4 m program p) 215 e ↔ (step m a b c (e 1,false) (e 2,false)) ∨ ((∃ v211 : Fin n, (reach (step m a b c) k (e 1,false) (v211,true)) ∧ (step m a b c (v211,true) (e 2,false))) ∨ (∃ v213 : Fin n, (reach (step m a b c) k (e 1,false) (v213,false)) ∧ (step m a b c (v213,false) (e 2,false)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=214) (r:=.or 137 214) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h137,h214,Function.update]
  have h216r (e : Env n) : Holds (round n 4 m program p) 216 e ↔ (reach (step m a b c) k (e 1,false) (e 2,false)) ∨ ((step m a b c (e 1,false) (e 2,false)) ∨ ((∃ v211 : Fin n, (reach (step m a b c) k (e 1,false) (v211,true)) ∧ (step m a b c (v211,true) (e 2,false))) ∨ (∃ v213 : Fin n, (reach (step m a b c) k (e 1,false) (v213,false)) ∧ (step m a b c (v213,false) (e 2,false))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=215) (r:=.or 1 215) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h1,h215,Function.update]
  have h216 (e : Env n) : Holds (round n 4 m program p) 216 e ↔ reach (step m a b c) (k+1) (e 1,false) (e 2,false) :=
    (h216r e).trans ((next (step m a b c) k (e 1) false (e 2) false).symm)
  have h217 (e : Env n) : Holds (round n 4 m program p) 217 e ↔ (reach (step m a b c) k (e 1,false) (e 3,true)) ∧ (step m a b c (e 3,true) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=216) (r:=.and 205 201) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h205,h201,Function.update]
  have h218 (e : Env n) : Holds (round n 4 m program p) 218 e ↔ ∃ v218 : Fin n, (reach (step m a b c) k (e 1,false) (v218,true)) ∧ (step m a b c (v218,true) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=217) (r:=.ex 3 217) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h217,Function.update]
  have h219 (e : Env n) : Holds (round n 4 m program p) 219 e ↔ (reach (step m a b c) k (e 1,false) (e 3,false)) ∧ (step m a b c (e 3,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=218) (r:=.and 203 184) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h203,h184,Function.update]
  have h220 (e : Env n) : Holds (round n 4 m program p) 220 e ↔ ∃ v220 : Fin n, (reach (step m a b c) k (e 1,false) (v220,false)) ∧ (step m a b c (v220,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=219) (r:=.ex 3 219) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h219,Function.update]
  have h221 (e : Env n) : Holds (round n 4 m program p) 221 e ↔ (∃ v218 : Fin n, (reach (step m a b c) k (e 1,false) (v218,true)) ∧ (step m a b c (v218,true) (e 2,true))) ∨ (∃ v220 : Fin n, (reach (step m a b c) k (e 1,false) (v220,false)) ∧ (step m a b c (v220,false) (e 2,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=220) (r:=.or 218 220) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h218,h220,Function.update]
  have h222 (e : Env n) : Holds (round n 4 m program p) 222 e ↔ (step m a b c (e 1,false) (e 2,true)) ∨ ((∃ v218 : Fin n, (reach (step m a b c) k (e 1,false) (v218,true)) ∧ (step m a b c (v218,true) (e 2,true))) ∨ (∃ v220 : Fin n, (reach (step m a b c) k (e 1,false) (v220,false)) ∧ (step m a b c (v220,false) (e 2,true)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=221) (r:=.or 147 221) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h147,h221,Function.update]
  have h223r (e : Env n) : Holds (round n 4 m program p) 223 e ↔ (reach (step m a b c) k (e 1,false) (e 2,true)) ∨ ((step m a b c (e 1,false) (e 2,true)) ∨ ((∃ v218 : Fin n, (reach (step m a b c) k (e 1,false) (v218,true)) ∧ (step m a b c (v218,true) (e 2,true))) ∨ (∃ v220 : Fin n, (reach (step m a b c) k (e 1,false) (v220,false)) ∧ (step m a b c (v220,false) (e 2,true))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=222) (r:=.or 2 222) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h2,h222,Function.update]
  have h223 (e : Env n) : Holds (round n 4 m program p) 223 e ↔ reach (step m a b c) (k+1) (e 1,false) (e 2,true) :=
    (h223r e).trans ((next (step m a b c) k (e 1) false (e 2) true).symm)
  have h224 (e : Env n) : Holds (round n 4 m program p) 224 e ↔ (reach (step m a b c) k (e 1,true) (e 3,true)) ∧ (step m a b c (e 3,true) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=223) (r:=.and 209 193) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h209,h193,Function.update]
  have h225 (e : Env n) : Holds (round n 4 m program p) 225 e ↔ ∃ v225 : Fin n, (reach (step m a b c) k (e 1,true) (v225,true)) ∧ (step m a b c (v225,true) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=224) (r:=.ex 3 224) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h224,Function.update]
  have h226 (e : Env n) : Holds (round n 4 m program p) 226 e ↔ (reach (step m a b c) k (e 1,true) (e 3,false)) ∧ (step m a b c (e 3,false) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=225) (r:=.and 207 173) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h207,h173,Function.update]
  have h227 (e : Env n) : Holds (round n 4 m program p) 227 e ↔ ∃ v227 : Fin n, (reach (step m a b c) k (e 1,true) (v227,false)) ∧ (step m a b c (v227,false) (e 2,false)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=226) (r:=.ex 3 226) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h226,Function.update]
  have h228 (e : Env n) : Holds (round n 4 m program p) 228 e ↔ (∃ v225 : Fin n, (reach (step m a b c) k (e 1,true) (v225,true)) ∧ (step m a b c (v225,true) (e 2,false))) ∨ (∃ v227 : Fin n, (reach (step m a b c) k (e 1,true) (v227,false)) ∧ (step m a b c (v227,false) (e 2,false))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=227) (r:=.or 225 227) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h225,h227,Function.update]
  have h229 (e : Env n) : Holds (round n 4 m program p) 229 e ↔ (step m a b c (e 1,true) (e 2,false)) ∨ ((∃ v225 : Fin n, (reach (step m a b c) k (e 1,true) (v225,true)) ∧ (step m a b c (v225,true) (e 2,false))) ∨ (∃ v227 : Fin n, (reach (step m a b c) k (e 1,true) (v227,false)) ∧ (step m a b c (v227,false) (e 2,false)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=228) (r:=.or 156 228) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h156,h228,Function.update]
  have h230r (e : Env n) : Holds (round n 4 m program p) 230 e ↔ (reach (step m a b c) k (e 1,true) (e 2,false)) ∨ ((step m a b c (e 1,true) (e 2,false)) ∨ ((∃ v225 : Fin n, (reach (step m a b c) k (e 1,true) (v225,true)) ∧ (step m a b c (v225,true) (e 2,false))) ∨ (∃ v227 : Fin n, (reach (step m a b c) k (e 1,true) (v227,false)) ∧ (step m a b c (v227,false) (e 2,false))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=229) (r:=.or 3 229) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h3,h229,Function.update]
  have h230 (e : Env n) : Holds (round n 4 m program p) 230 e ↔ reach (step m a b c) (k+1) (e 1,true) (e 2,false) :=
    (h230r e).trans ((next (step m a b c) k (e 1) true (e 2) false).symm)
  have h231 (e : Env n) : Holds (round n 4 m program p) 231 e ↔ (reach (step m a b c) k (e 1,true) (e 3,true)) ∧ (step m a b c (e 3,true) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=230) (r:=.and 209 201) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h209,h201,Function.update]
  have h232 (e : Env n) : Holds (round n 4 m program p) 232 e ↔ ∃ v232 : Fin n, (reach (step m a b c) k (e 1,true) (v232,true)) ∧ (step m a b c (v232,true) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=231) (r:=.ex 3 231) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h231,Function.update]
  have h233 (e : Env n) : Holds (round n 4 m program p) 233 e ↔ (reach (step m a b c) k (e 1,true) (e 3,false)) ∧ (step m a b c (e 3,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=232) (r:=.and 207 184) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h207,h184,Function.update]
  have h234 (e : Env n) : Holds (round n 4 m program p) 234 e ↔ ∃ v234 : Fin n, (reach (step m a b c) k (e 1,true) (v234,false)) ∧ (step m a b c (v234,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=233) (r:=.ex 3 233) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h233,Function.update]
  have h235 (e : Env n) : Holds (round n 4 m program p) 235 e ↔ (∃ v232 : Fin n, (reach (step m a b c) k (e 1,true) (v232,true)) ∧ (step m a b c (v232,true) (e 2,true))) ∨ (∃ v234 : Fin n, (reach (step m a b c) k (e 1,true) (v234,false)) ∧ (step m a b c (v234,false) (e 2,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=234) (r:=.or 232 234) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h232,h234,Function.update]
  have h236 (e : Env n) : Holds (round n 4 m program p) 236 e ↔ (step m a b c (e 1,true) (e 2,true)) ∨ ((∃ v232 : Fin n, (reach (step m a b c) k (e 1,true) (v232,true)) ∧ (step m a b c (v232,true) (e 2,true))) ∨ (∃ v234 : Fin n, (reach (step m a b c) k (e 1,true) (v234,false)) ∧ (step m a b c (v234,false) (e 2,true)))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=235) (r:=.or 164 235) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h164,h235,Function.update]
  have h237r (e : Env n) : Holds (round n 4 m program p) 237 e ↔ (reach (step m a b c) k (e 1,true) (e 2,true)) ∨ ((step m a b c (e 1,true) (e 2,true)) ∨ ((∃ v232 : Fin n, (reach (step m a b c) k (e 1,true) (v232,true)) ∧ (step m a b c (v232,true) (e 2,true))) ∨ (∃ v234 : Fin n, (reach (step m a b c) k (e 1,true) (v234,false)) ∧ (step m a b c (v234,false) (e 2,true))))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=236) (r:=.or 4 236) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h4,h236,Function.update]
  have h237 (e : Env n) : Holds (round n 4 m program p) 237 e ↔ reach (step m a b c) (k+1) (e 1,true) (e 2,true) :=
    (h237r e).trans ((next (step m a b c) k (e 1) true (e 2) true).symm)
  have h238 (e : Env n) : Holds (round n 4 m program p) 238 e ↔ e 2 = e 1 := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=237) (r:=.eq 2 1) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,Function.update]
  have h239 (e : Env n) : Holds (round n 4 m program p) 239 e ↔ (reach (step m a b c) (k+1) (e 1,true) (e 2,false)) ∧ (reach (step m a b c) (k+1) (e 1,false) (e 2,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=238) (r:=.and 230 223) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h230,h223,Function.update]
  have h240 (e : Env n) : Holds (round n 4 m program p) 240 e ↔ (e 2 = e 1) ∧ ((reach (step m a b c) (k+1) (e 1,true) (e 2,false)) ∧ (reach (step m a b c) (k+1) (e 1,false) (e 2,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=239) (r:=.and 238 239) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h238,h239,Function.update]
  have h241r (e : Env n) : Holds (round n 4 m program p) 241 e ↔ ∃ v241 : Fin n, (v241 = e 1) ∧ ((reach (step m a b c) (k+1) (e 1,true) (v241,false)) ∧ (reach (step m a b c) (k+1) (e 1,false) (v241,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=240) (r:=.ex 2 240) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h240,Function.update]
  have h241 (e : Env n) : Holds (round n 4 m program p) 241 e ↔ (reach (step m a b c) (k+1) (e 1,true) (e 1,false)) ∧ (reach (step m a b c) (k+1) (e 1,false) (e 1,true)) :=
    (h241r e).trans (exists_eq_left)
  have h242 (e : Env n) : Holds (round n 4 m program p) 242 e ↔ ∃ v242 : Fin n, (reach (step m a b c) (k+1) (v242,true) (v242,false)) ∧ (reach (step m a b c) (k+1) (v242,false) (v242,true)) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=241) (r:=.ex 1 241) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h241,Function.update]
  have h243 (e : Env n) : Holds (round n 4 m program p) 243 e ↔ ¬ (∃ v242 : Fin n, (reach (step m a b c) (k+1) (v242,true) (v242,false)) ∧ (reach (step m a b c) (k+1) (v242,false) (v242,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=242) (r:=.not 242) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h242,Function.update]
  have h244r (e : Env n) : Holds (round n 4 m program p) 244 e ↔ ∃ v244 : Fin n, ¬ (∃ v242 : Fin n, (reach (step m a b c) (k+1) (v242,true) (v242,false)) ∧ (reach (step m a b c) (k+1) (v242,false) (v242,true))) := by
    apply (ruleSem (rules:=program) (p:=p) (m:=m) (i:=243) (r:=.ex 1 243) (by rfl) (by decide) (by unfold positiveReads; decide) (by unfold varsOK; decide) e).trans
    simp [Sem,h243,Function.update]
  have h244 (e : Env n) : Holds (round n 4 m program p) 244 e ↔ ¬ (∃ x : Fin n, (reach (step m a b c) (k+1) (x,true) (x,false)) ∧ (reach (step m a b c) (k+1) (x,false) (x,true))) :=
    (h244r e).trans (⟨fun ⟨_, h⟩ => h, fun h => ⟨a, h⟩⟩)
  exact ⟨⟨h216,h223,h230,h237⟩,h244⟩


theorem initial {n} (m : Nat) (a b c : Fin n) : Inv m a b c 0 (program.map fun _ => 0) := by
  have hz (i : Nat) : getRel (program.map fun _ => 0) i = 0 := by
    simp [getRel,List.getD_eq_getElem?_getD,List.getElem?_map]
  unfold Inv Tag Holds
  simp only [hz,reach]
  simp

theorem iterEnd (n m : Nat) : ∀ k (s : List Nat),
    iter n 4 m program (k+1) s = round n 4 m program (iter n 4 m program k s) := by
  intro k; induction k with
  | zero => intro s; rfl
  | succ k ih => intro s; exact ih (round n 4 m program s)

theorem everyRound {n} (m : Nat) (a b c : Fin n)
    (ha : Least (fun x => ∃ y z, Tri m x y z) a) (hb : Least (fun y => ∃ z, Tri m a y z) b)
    (hc : Least (fun z => Tri m a b z) c) (k : Nat) :
    Inv m a b c k (iter n 4 m program k (program.map fun _ => 0)) := by
  induction k with
  | zero => exact initial m a b c
  | succ k ih =>
    rw [iterEnd]
    exact (roundSpec m a b c ha hb hc k _ ih).1

set_option maxRecDepth 20000 in
theorem allBits {n m} (a : Fin n) (p : List Nat) {Q : Prop}
    (h : Tag (n:=n) (round n 4 m program p) 244 (fun _ => Q)) :
    getRel (round n 4 m program p) 244 = 2 ^ (n^4) - 1 ↔ Q := by
  constructor
  · intro eq
    apply (h (fun _ => a)).1
    unfold Holds
    rw [eq,Nat.testBit_two_pow_sub_one]
    simpa using pack_lt (fun _ => a)
  · intro hq
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ht : t < n^4
    · obtain ⟨e,hp⟩ := pack_surj ht
      have ok := (h e).2 hq
      simpa only [Holds,hp,ht,decide_true] using ok
    · rw [rule_read (i:=244-1) (r:=.ex 1 (244-1)) program p (by rfl) (by decide) (by unfold positiveReads; decide)]
      simp [evalRule,tb_maskOf,ht]

set_option maxRecDepth 20000 in
theorem solve {n m : Nat} (hn : 1 ≤ n) (a b c : Fin n)
    (ha : Least (fun x => ∃ y z, Tri m x y z) a) (hb : Least (fun y => ∃ z, Tri m a y z) b)
    (hc : Least (fun z => Tri m a b z) c) :
    answer n 4 m program = threeCol n m := by
  have len : program.length = 244 := by decide
  let K := program.length * n ^ 4
  have bound : Fintype.card ((Fin n × Bool) × (Fin n × Bool)) < K := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,K,len]
    have hle : n^2 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
    have hpos : 0 < n^2 := by positivity
    rw [show n * 2 * (n * 2) = 4 * n^2 by ring]
    omega
  obtain ⟨j,hj⟩ : ∃ j, K = j+1 := ⟨K-1,by omega⟩
  let start := program.map (fun _ => 0)
  let p := iter n 4 m program j start
  have good := (roundSpec m a b c ha hb hc j p (everyRound m a b c ha hb hc j)).2
  apply Bool.eq_iff_iff.mpr
  change (getRel (iter n 4 m program K start) program.length == 2^(n^4)-1) = true ↔ _
  rw [hj,iterEnd,len,beq_iff_eq]
  rw [allBits a p good, colorPath hc.1]
  simp only [← hj,complete _ bound]

theorem main (n m : ℕ) (hn : 1 ≤ n) (u v w : ℕ) (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : adj m u v = true) (huw : adj m u w = true) (hvw : adj m v w = true)
    (cover : ∀ x : ℕ, x < n → x ≠ u → x ≠ v → x ≠ w →
      (adj m u x = true ∨ adj m v x = true ∨ adj m w x = true)) :
    answer n 4 m program = threeCol n m := by
  have existsTri : ∃ a b c : Fin n, Tri m a b c := by
    refine ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,huv,huw,hvw,?_⟩
    intro x
    by_cases hx : x.val = u
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hx))))
    by_cases hy : x.val = v
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hy)))))
    by_cases hz : x.val = w
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hz)))))
    rcases cover x x.isLt hx hy hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨a,ha⟩ := select (P := fun x => ∃ y z, Tri m x y z) existsTri
  obtain ⟨b,hb⟩ := select (P := fun y => ∃ z, Tri m a y z) ha.1
  obtain ⟨c,hc⟩ := select (P := fun z => Tri m a b z) hb.1
  exact solve hn a b c ha hb hc

end PEqualNP.Outside.L_lib_24598

set_option maxRecDepth 20000 in
theorem PEqualNP.Outside.L_lib_24598 : ∃ rules : List PEqualNP.UniformTemplate.Rule,
  PEqualNP.UniformTemplate.WellFormed 4 true rules = true ∧ rules.length ≤ 512 ∧
  ∀ n m : ℕ, 1 ≤ n →
    (∃ a b c : ℕ, a < n ∧ b < n ∧ c < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧ PEqualNP.UniformTemplate.adj m a c = true ∧ PEqualNP.UniformTemplate.adj m b c = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → v ≠ c →
        (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true ∨ PEqualNP.UniformTemplate.adj m c v = true)) →
    PEqualNP.UniformTemplate.answer n 4 m rules = PEqualNP.UniformTemplate.threeCol n m := by
  refine ⟨PEqualNP.Outside.L_lib_24598.program, by decide, by decide, ?_⟩
  rintro n m hn ⟨u,v,w,hu,hv,hw,huv,huw,hvw,cover⟩
  exact PEqualNP.Outside.L_lib_24598.main n m hn u v w hu hv hw huv huw hvw cover

