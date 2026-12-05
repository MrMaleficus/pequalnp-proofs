import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115669

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 64

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 32 := ((x >>> 32) ^^^ x).setWidth 32
def cuts (m : BitVec 32) (ws : List W) : BitVec 32 := ws.foldr (fun w v => sep w ||| v) m

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))


abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 32) (w : W) : Prop :=
  w.getLsbD (32+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 32) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem sep_spec (w : W) (i : Fin 32) : (sep w).getLsbD i.val = true ↔ differs i w := by
  have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
  simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_spec (m : BitVec 32) (ws : List W) (i : Fin 32) :
    (cuts m ws).getLsbD i.val = true ↔ (m.getLsbD i.val = true ∨ ∃ w ∈ ws, differs i w) := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts m rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    constructor
    · rintro (h | h | ⟨w, hw, hd⟩)
      · exact .inr ⟨a, List.mem_cons_self, h⟩
      · exact .inl h
      · exact .inr ⟨w, List.mem_cons_of_mem _ hw, hd⟩
    · rintro (h | ⟨w, hw, hd⟩)
      · exact .inr (.inl h)
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact .inl hd
        · exact .inr (.inr ⟨w, hw, hd⟩)

theorem differs_not (i : Fin 32) (w : W) (h : differs i w) : differs i (~~~w) := by
  unfold differs at h ⊢
  have hi : 32+i.val < 64 := by omega
  have hi' : i.val < 64 := by omega
  simp only [BitVec.getLsbD_not, hi, hi', decide_true, Bool.true_and]
  intro e
  apply h
  cases hA : w.getLsbD (32+i.val) <;> cases hB : w.getLsbD i.val <;> simp_all

theorem cuts_full {goal g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts (~~~sep goal) ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  change (cuts (~~~sep goal) ws)[j] = (BitVec.allOnes 32)[j]
  rw [BitVec.getElem_allOnes, ← BitVec.getLsbD_eq_getElem hj]
  apply (cuts_spec _ ws ⟨j, hj⟩).mpr
  by_cases hs : (sep goal).getLsbD j = true
  · right
    have hdg : differs ⟨j, hj⟩ goal := (sep_spec goal ⟨j, hj⟩).mp hs
    have hdt : differs ⟨j, hj⟩ g := by
      rcases hg with e | e
      · rw [e]; exact hdg
      · rw [e]; exact differs_not _ _ hdg
    obtain ⟨w, hw, hD⟩ := live_separates (differs ⟨j, hj⟩) hdt (ops_differs ⟨j, hj⟩) h
    exact ⟨w, List.mem_toFinset.mp hw, hD⟩
  · left
    simp only [BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
    simpa using hs

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (m : BitVec 32) (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts m r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized (m : BitVec 32) (goal : W) : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch m extra (optimized m goal k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (m : BitVec 32) (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts m (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch m extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {goal g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized (~~~sep goal) goal n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch (~~~sep goal) extra (optimized (~~~sep goal) goal k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (~~~sep goal) (optimized (~~~sep goal) goal k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (m : BitVec 32) (goal : W) (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts m ws == -1) && optimized m goal n (n+1-ws.length) ws

theorem search_complete {goal g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search (~~~sep goal) goal n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

set_option maxRecDepth 5000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

def bit (k : Fin 64) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (BitVec.ofNat 64 0)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 5000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (goal : W) (h0 : goal ≠ 0) (h1 : goal ≠ ~~~0)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim (h0 zero)
    · exact False.elim (h1 ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def inputs : List W := [12297829747545254400, 14757451188031717546, 17365823868735900876, 18442505387680788720]

theorem inputs_distinct : inputs.Nodup := by decide +kernel

def rowCode : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 0, 1, 4, 5, 8, 9, 12, 13, 0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 1, 3, 5, 7, 9, 11, 13, 15, 2, 3, 6, 7, 10, 11, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15]

def p (c : ℕ) : Fin 4 → Bool := fun k => c.testBit k.val

def pt (j : Fin 64) : Fin 4 → Bool := fun k => (inputs.getD k.val 0)[j.val]

theorem pt_code : ∀ j : Fin 64, ∀ k : Fin 4, pt j k = p (rowCode.getD j.val 0) k := by decide +kernel

theorem rowCode_lt : ∀ j : Fin 64, rowCode.getD j.val 0 < 16 := by decide +kernel

def row (c : ℕ) : List Bool := [c.testBit 0, c.testBit 1, c.testBit 2, c.testBit 3]

theorem ofFn_p (c : ℕ) : List.ofFn (p c) = row c := by
  simp [List.ofFn_succ, p, row]

theorem vec_code : ∀ b0 b1 b2 b3 : Bool, ∀ k : Fin 4,
    (![b0, b1, b2, b3] : Fin 4 → Bool) k = p (b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat) k := by
  decide

theorem x_code (x : Fin 4 → Bool) : ∃ c, c < 16 ∧ x = p c := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext k
    fin_cases k <;> rfl
  refine ⟨(x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat, ?_, ?_⟩
  · cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
  · funext k
    rw [← vec_code (x 0) (x 1) (x 2) (x 3) k]
    exact congrFun hx k

def Gb (bs : List Bool) : W := (BitVec.ofBoolListLE (rowCode.map fun c => bs.getD c false)).setWidth 64

theorem Gb_bit (bs : List Bool) (j : Fin 64) : (Gb bs)[j.val] = bs.getD (rowCode.getD j.val 0) false := by
  have hl : rowCode.length = 64 := rfl
  have hj : j.val < rowCode.length := by rw [hl]; exact j.isLt
  rw [← BitVec.getLsbD_eq_getElem]
  simp only [Gb, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, j.isLt, decide_true, Bool.true_and]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

def bsf (f : (Fin 4 → Bool) → Bool) : List Bool := (List.range 16).map fun c => f (p c)

theorem bsf_get (f : (Fin 4 → Bool) → Bool) (c : ℕ) (hc : c < 16) : (bsf f).getD c false = f (p c) := by
  simp [bsf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]

def bsNum (bs : List Bool) : ℕ := bs.foldr (fun b acc => 2 * acc + b.toNat) 0

def monoC (C : Circuit) : Bool :=
  C.gates.all fun g => (match g.op with
    | .and => true
    | .or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

def evalOK (C : Circuit) (bs : List Bool) : Bool :=
  (List.range 16).all fun c => C.eval (row c) == bs.getD c false

def lowOK (bs : List Bool) (g : W) (m : BitVec 32) (n : ℕ) : Bool :=
  (Gb bs == g) && (g != 0) && (g != ~~~0) && (m == ~~~sep g) && !(search m g n inputs)

def data : List (ℕ × Circuit × ℕ × ℕ) := [
  (0, ⟨[], 4⟩, 0, 4294967295),
  (32768, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 9259542121117908992, 2139062143),
  (32896, ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩], 5⟩, 9261802753531838464, 4286019447),
  (34816, ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩], 5⟩, 9836038195240763392, 2013224799),
  (34944, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 9838298827654692864, 4160182103),
  (34952, ⟨[⟨.and, [0, 1]⟩], 4⟩, 9838301035402625024, 4294923605),
  (40960, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩], 5⟩, 11574392604464283648, 1600126783),
  (41088, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 11576653236878213120, 3747084087),
  (41120, ⟨[⟨.and, [0, 2]⟩], 4⟩, 11577216204548376576, 4283825971),
  (43008, ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 12150888678587138048, 1474289439),
  (43136, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩], 8⟩, 12153149311001067520, 3621246743),
  (43144, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 12153151518748999680, 3755988245),
  (43168, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 12153712278671230976, 4157988627),
  (43176, ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩], 5⟩, 12153714486419163136, 4292730129),
  (43520, ⟨[⟨.and, [0, 3]⟩], 4⟩, 12295003935384576000, 1442840335),
  (43648, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 12297264567798505472, 3589797639),
  (43656, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩], 5⟩, 12297266775546437632, 3724539141),
  (43680, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩], 5⟩, 12297827535468668928, 4126539523),
  (43688, ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩], 6⟩, 12297829743216601088, 4261281025),
  (43690, ⟨[], 0⟩, 12297829747545254400, 4294967040),
  (49152, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩], 5⟩, 13889312906798956672, 1061109759),
  (49280, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 5]⟩], 6⟩, 13891573539212886144, 3208067063),
  (49344, ⟨[⟨.and, [1, 2]⟩], 4⟩, 13892703838239981704, 4281545727),
  (51200, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 5]⟩], 6⟩, 14465808980921811072, 935272415),
  (51328, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 7]⟩], 8⟩, 14468069613335740544, 3082229719),
  (51336, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩], 6⟩, 14468071821083672704, 3216971221),
  (51392, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 5]⟩], 6⟩, 14469199912362836104, 4155708383),
  (51400, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩], 5⟩, 14469202120110768264, 4290449885),
  (52224, ⟨[⟨.and, [1, 3]⟩], 4⟩, 14754056949263761568, 872353791),
  (52352, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩], 6⟩, 14756317581677691040, 3019311095),
  (52360, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩], 5⟩, 14756319789425623200, 3154052597),
  (52416, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩], 5⟩, 14757447880704786600, 4092789759),
  (52424, ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩], 6⟩, 14757450088452718760, 4227531261),
  (52428, ⟨[], 1⟩, 14757451188031717546, 4294902015),
  (57344, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 5]⟩], 6⟩, 16204163390145331328, 522174399),
  (57472, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [2, 7]⟩], 8⟩, 16206424022559260800, 2669131703),
  (57504, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩], 6⟩, 16206986990229424256, 3205873587),
  (57536, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 5]⟩], 6⟩, 16207554321586356360, 3742610367),
  (57568, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩], 5⟩, 16208117289256519816, 4279352251),
  (59392, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 16780659464268185728, 396337055),
  (59520, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [8, 9]⟩], 10⟩, 16782920096682115200, 2543294359),
  (59528, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 16782922304430047360, 2678035861),
  (59552, ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩, 16783483064352278656, 3080036243),
  (59560, ⟨[⟨.and, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩, 16783485272100210816, 3214777745),
  (59584, ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 7]⟩], 8⟩, 16784050395709210760, 3616773023),
  (59592, ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 16784052603457142920, 3751514525),
  (59616, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 16784613363379374216, 4153514907),
  (59624, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [5, 6]⟩], 7⟩, 16784615571127306376, 4288256409),
  (59904, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩], 6⟩, 16924774721065623680, 364887951),
  (60032, ⟨[⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩, 16927035353479553152, 2511845255),
  (60040, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 7]⟩], 8⟩, 16927037561227485312, 2646586757),
  (60064, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 7]⟩], 8⟩, 16927598321149716608, 3048587139),
  (60072, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩], 9⟩, 16927600528897648768, 3183328641),
  (60074, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩], 6⟩, 16927600533226302080, 3217014656),
  (60096, ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩], 6⟩, 16928165652506648712, 3585323919),
  (60104, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩], 7⟩, 16928167860254580872, 3720065421),
  (60128, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [4, 6]⟩], 7⟩, 16928728620176812168, 4122065803),
  (60136, ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 16928730827924744328, 4256807305),
  (60138, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [0, 4]⟩], 5⟩, 16928730832253397640, 4290493320),
  (60416, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩], 6⟩, 17068907432610136224, 333418431),
  (60544, ⟨[⟨.and, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [6, 7]⟩], 8⟩, 17071168065024065696, 2480375735),
  (60552, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 17071170272771997856, 2615117237),
  (60576, ⟨[⟨.and, [0, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 5]⟩], 6⟩, 17071731032694229152, 3017117619),
  (60584, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 6]⟩], 7⟩, 17071733240442161312, 3151859121),
  (60608, ⟨[⟨.and, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 17072298364051161256, 3553854399),
  (60616, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩], 9⟩, 17072300571799093416, 3688595901),
  (60620, ⟨[⟨.and, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 17072301671378092202, 3755966655),
  (60640, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩], 7⟩, 17072861331721324712, 4090596283),
  (60648, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 17072863539469256872, 4225337785),
  (60652, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 4]⟩], 5⟩, 17072864639048255658, 4292708539),
  (60928, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩], 5⟩, 17213022689407574176, 301969327),
  (61056, ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 17215283321821503648, 2448926631),
  (61064, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩], 7⟩, 17215285529569435808, 2583668133),
  (61088, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩], 7⟩, 17215846289491667104, 2985668515),
  (61096, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 17215848497239599264, 3120410017),
  (61098, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 4]⟩], 5⟩, 17215848501568252576, 3154096032),
  (61120, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 6]⟩], 7⟩, 17216413620848599208, 3522405295),
  (61128, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩], 8⟩, 17216415828596531368, 3657146797),
  (61132, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 4]⟩], 5⟩, 17216416928175530154, 3724517551),
  (61152, ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩], 6⟩, 17216976588518762664, 4059147179),
  (61160, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 17216978796266694824, 4193888681),
  (61162, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 5]⟩], 6⟩, 17216978800595348136, 4227574696),
  (61164, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 17216979895845693610, 4261259435),
  (61166, ⟨[⟨.or, [0, 1]⟩], 4⟩, 17216979900174346922, 4294945450),
  (61440, ⟨[⟨.and, [2, 3]⟩], 4⟩, 17361588494379565248, 252706815),
  (61568, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩], 6⟩, 17363849126793494720, 2399664119),
  (61600, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩], 5⟩, 17364412094463658176, 2936406003),
  (61632, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩], 5⟩, 17364979425820590280, 3473142783),
  (61664, ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩], 6⟩, 17365542393490753736, 4009884667),
  (61680, ⟨[], 2⟩, 17365823868735900876, 4278255615),
  (63488, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩], 6⟩, 17938084568502419648, 126869471),
  (63616, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 17940345200916349120, 2273826775),
  (63624, ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩], 6⟩, 17940347408664281280, 2408568277),
  (63648, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [4, 7]⟩], 8⟩, 17940908168586512576, 2810568659),
  (63656, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 6]⟩], 7⟩, 17940910376334444736, 2945310161),
  (63680, ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 17941475499943444680, 3347305439),
  (63688, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 6]⟩], 7⟩, 17941477707691376840, 3482046941),
  (63712, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 8]⟩], 9⟩, 17942038467613608136, 3884047323),
  (63720, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩], 8⟩, 17942040675361540296, 4018788825),
  (63728, ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩], 6⟩, 17942319942858755276, 4152418271),
  (63736, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩], 5⟩, 17942322150606687436, 4287159773),
  (64000, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩], 5⟩, 18082199825299857600, 95420367),
  (64128, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩, 18084460457713787072, 2242377671),
  (64136, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 6]⟩], 7⟩, 18084462665461719232, 2377119173),
  (64160, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩], 7⟩, 18085023425383950528, 2779119555),
  (64168, ⟨[⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 18085025633131882688, 2913861057),
  (64170, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 4]⟩], 5⟩, 18085025637460536000, 2947547072),
  (64192, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [4, 6]⟩], 7⟩, 18085590756740882632, 3315856335),
  (64200, ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩], 6⟩, 18085592964488814792, 3450597837),
  (64224, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 18086153724411046088, 3852598219),
  (64232, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 7]⟩], 8⟩, 18086155932158978248, 3987339721),
  (64234, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [0, 5]⟩], 6⟩, 18086155936487631560, 4021025736),
  (64240, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩], 5⟩, 18086435199656193228, 4120969167),
  (64248, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 5]⟩], 6⟩, 18086437407404125388, 4255710669),
  (64250, ⟨[⟨.or, [0, 2]⟩], 4⟩, 18086437411732778700, 4289396684),
  (64512, ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩], 5⟩, 18226332536844370144, 63950847),
  (64640, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 7]⟩], 8⟩, 18228593169258299616, 2210908151),
  (64648, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [5, 6]⟩], 7⟩, 18228595377006231776, 2345649653),
  (64672, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩], 7⟩, 18229156136928463072, 2747650035),
  (64680, ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 5]⟩], 6⟩, 18229158344676395232, 2882391537),
  (64704, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 6]⟩], 7⟩, 18229723468285395176, 3284386815),
  (64712, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 18229725676033327336, 3419128317),
  (64716, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩], 5⟩, 18229726775612326122, 3486499071),
  (64736, ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 18230286435955558632, 3821128699),
  (64744, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 18230288643703490792, 3955870201),
  (64748, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 18230289743282489578, 4023240955),
  (64752, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩], 5⟩, 18230567911200705772, 4089499647),
  (64760, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 5]⟩], 6⟩, 18230570118948637932, 4224241149),
  (64764, ⟨[⟨.or, [1, 2]⟩], 4⟩, 18230571218527636718, 4291611903),
  (65024, ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 5]⟩], 6⟩, 18370447793641808096, 32501743),
  (65152, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩, 18372708426055737568, 2179459047),
  (65160, ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 18372710633803669728, 2314200549),
  (65184, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 18373271393725901024, 2716200931),
  (65192, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩, 18373273601473833184, 2850942433),
  (65194, ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [0, 5]⟩], 6⟩, 18373273605802486496, 2884628448),
  (65216, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 7]⟩], 8⟩, 18373838725082833128, 3252937711),
  (65224, ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [5, 7]⟩], 8⟩, 18373840932830765288, 3387679213),
  (65228, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 18373842032409764074, 3455049967),
  (65248, ⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩], 8⟩, 18374401692752996584, 3789679595),
  (65256, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩, 18374403900500928744, 3924421097),
  (65258, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 7]⟩], 8⟩, 18374403904829582056, 3958107112),
  (65260, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩], 8⟩, 18374405000079927530, 3991791851),
  (65262, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [4, 5]⟩], 6⟩, 18374405004408580842, 4025477866),
  (65264, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [2, 5]⟩], 6⟩, 18374683167998143724, 4058050543),
  (65272, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [2, 7]⟩], 8⟩, 18374685375746075884, 4192792045),
  (65274, ⟨[⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [0, 5]⟩], 6⟩, 18374685380074729196, 4226478060),
  (65276, ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 18374686475325074670, 4260162799),
  (65278, ⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩], 5⟩, 18374686479653727982, 4293848814),
  (65280, ⟨[], 3⟩, 18442505387680788720, 16777215),
  (65408, ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩], 6⟩, 18444766020094718192, 2163734519),
  (65416, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 4]⟩], 5⟩, 18444768227842650352, 2298476021),
  (65440, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩], 5⟩, 18445328987764881648, 2700476403),
  (65448, ⟨[⟨.or, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [3, 5]⟩], 6⟩, 18445331195512813808, 2835217905),
  (65450, ⟨[⟨.or, [0, 3]⟩], 4⟩, 18445331199841467120, 2868903920),
  (65472, ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 4]⟩], 5⟩, 18445896319121813752, 3237213183),
  (65480, ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩], 6⟩, 18445898526869745912, 3371954685),
  (65484, ⟨[⟨.or, [1, 3]⟩], 4⟩, 18445899626448744698, 3439325439),
  (65504, ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [3, 5]⟩], 6⟩, 18446459286791977208, 3773955067),
  (65512, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 7]⟩], 8⟩, 18446461494539909368, 3908696569),
  (65514, ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 5]⟩], 6⟩, 18446461498868562680, 3942382584),
  (65516, ⟨[⟨.and, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 5]⟩], 6⟩, 18446462594118908154, 3976067323),
  (65518, ⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩], 5⟩, 18446462598447561466, 4009753338),
  (65520, ⟨[⟨.or, [2, 3]⟩], 4⟩, 18446740762037124348, 4042326015),
  (65528, ⟨[⟨.and, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 5]⟩], 6⟩, 18446742969785056508, 4177067517),
  (65530, ⟨[⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩], 5⟩, 18446742974113709820, 4210753532),
  (65532, ⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩], 5⟩, 18446744069364055294, 4244438271),
  (65534, ⟨[⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [4, 5]⟩], 6⟩, 18446744073692708606, 4278124286),
  (65535, ⟨[⟨.and, []⟩], 4⟩, 18446744073709551615, 4294967295)]

def okL (bs : List Bool) : Bool :=
  match data.lookup (bsNum bs) with
  | none => false
  | some (C, gN, mN) => monoC C && evalOK C bs &&
      (decide (C.size ≤ 1) || lowOK bs (BitVec.ofNat 64 gN) (BitVec.ofNat 32 mN) (C.size - 2))

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all16 : ∀ b0 : Bool, ∀ b1 : Bool, (!b0 || b1) = true → ∀ b2 : Bool, (!b0 || b2) = true → ∀ b3 : Bool, (!b2 || b3) = true → (!b1 || b3) = true → ∀ b4 : Bool, (!b0 || b4) = true → ∀ b5 : Bool, (!b4 || b5) = true → (!b1 || b5) = true → ∀ b6 : Bool, (!b4 || b6) = true → (!b2 || b6) = true → ∀ b7 : Bool, (!b6 || b7) = true → (!b5 || b7) = true → (!b3 || b7) = true → ∀ b8 : Bool, (!b0 || b8) = true → ∀ b9 : Bool, (!b8 || b9) = true → (!b1 || b9) = true → ∀ b10 : Bool, (!b8 || b10) = true → (!b2 || b10) = true → ∀ b11 : Bool, (!b10 || b11) = true → (!b9 || b11) = true → (!b3 || b11) = true → ∀ b12 : Bool, (!b8 || b12) = true → (!b4 || b12) = true → ∀ b13 : Bool, (!b12 || b13) = true → (!b9 || b13) = true → (!b5 || b13) = true → ∀ b14 : Bool, (!b12 || b14) = true → (!b10 || b14) = true → (!b6 || b14) = true → ∀ b15 : Bool, (!b14 || b15) = true → (!b13 || b15) = true → (!b11 || b15) = true → (!b7 || b15) = true → 
    okL [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] = true := by
  decide +kernel

theorem monoC_sound (C : Circuit) (h : monoC C = true) : Monotone2 C := by
  intro g hg
  have hh := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨h1, h2⟩ := hh
  refine ⟨?_, h2⟩
  cases hop : g.op <;> simp_all

theorem lower_bound (f : (Fin 4 → Bool) → Bool) (g : W) (m : BitVec 32) (n : ℕ)
    (hsample : ∀ j : Fin 64, f (pt j) = g[j.val]) (h0 : g ≠ 0) (h1 : g ≠ ~~~0) (hm : m = ~~~sep g)
    (hsearch : search m g n inputs = false)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 4 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 64) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k g := by
    let x (j : Fin 4) : Bool := bit k (inputs.getD j.val 0)
    have width : inputs.length = 4 := rfl
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro j hj hsmall
        have hlt : j < inputs.length := by simpa using hsmall
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k g
    rw [← same, he]
    exact hsample k
  obtain ⟨t,ht,run⟩ := compile gs o hg g h0 h1 inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have found := search_complete ht n inputs inputs_distinct (lift low run)
  rw [← hm, hsearch] at found
  exact Bool.false_ne_true found

theorem main_aux (f : (Fin 4 → Bool) → Bool) (s : ℕ) (hf : Monotone f)
    (C : Circuit) (hC : FanInTwo C) (hs : C.size ≤ s)
    (he : ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 4 → Bool, D.eval (List.ofFn x) = f x := by
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · have key : ∀ a b : Fin 4 → Bool, a ≤ b → (!f a || f b) = true := by
      intro a b hab
      have hle := hf hab
      revert hle
      cases f a <;> cases f b <;> decide
    have hok : okL (bsf f) = true := all16 (f (p 0)) (f (p 1)) (key (p 0) (p 1) (by decide)) (f (p 2)) (key (p 0) (p 2) (by decide)) (f (p 3)) (key (p 2) (p 3) (by decide)) (key (p 1) (p 3) (by decide)) (f (p 4)) (key (p 0) (p 4) (by decide)) (f (p 5)) (key (p 4) (p 5) (by decide)) (key (p 1) (p 5) (by decide)) (f (p 6)) (key (p 4) (p 6) (by decide)) (key (p 2) (p 6) (by decide)) (f (p 7)) (key (p 6) (p 7) (by decide)) (key (p 5) (p 7) (by decide)) (key (p 3) (p 7) (by decide)) (f (p 8)) (key (p 0) (p 8) (by decide)) (f (p 9)) (key (p 8) (p 9) (by decide)) (key (p 1) (p 9) (by decide)) (f (p 10)) (key (p 8) (p 10) (by decide)) (key (p 2) (p 10) (by decide)) (f (p 11)) (key (p 10) (p 11) (by decide)) (key (p 9) (p 11) (by decide)) (key (p 3) (p 11) (by decide)) (f (p 12)) (key (p 8) (p 12) (by decide)) (key (p 4) (p 12) (by decide)) (f (p 13)) (key (p 12) (p 13) (by decide)) (key (p 9) (p 13) (by decide)) (key (p 5) (p 13) (by decide)) (f (p 14)) (key (p 12) (p 14) (by decide)) (key (p 10) (p 14) (by decide)) (key (p 6) (p 14) (by decide)) (f (p 15)) (key (p 14) (p 15) (by decide)) (key (p 13) (p 15) (by decide)) (key (p 11) (p 15) (by decide)) (key (p 7) (p 15) (by decide))
    unfold okL at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i D gN mN heq
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hmD, hevD⟩, hsz⟩ := hok
      have hev : ∀ x : Fin 4 → Bool, D.eval (List.ofFn x) = f x := by
        intro x
        obtain ⟨c, hc, rfl⟩ := x_code x
        have h := List.all_eq_true.mp hevD c (List.mem_range.mpr hc)
        rw [ofFn_p, ← bsf_get f c hc]
        exact beq_iff_eq.mp h
      refine ⟨D, monoC_sound D hmD, ?_, hev⟩
      obtain ⟨g, mem, op⟩ := hasNot
      have short : binaryCost C.gates < C.size :=
        (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
          ⟨g, mem, by simp [isBinary, op]⟩
      rcases hsz with small | low
      · omega
      · simp only [lowOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at low
        obtain ⟨⟨⟨⟨hG, hne0⟩, hne1⟩, hmm⟩, hsr⟩ := low
        have hsample : ∀ j : Fin 64, f (pt j) = (BitVec.ofNat 64 gN)[j.val] := by
          intro j
          rw [← hG, Gb_bit, bsf_get f _ (rowCode_lt j)]
          exact congrArg f (funext (pt_code j))
        have bound := lower_bound f (BitVec.ofNat 64 gN) (BitVec.ofNat 32 mN) (D.size - 2)
          hsample hne0 hne1 hmm hsr C.gates C.output hC he
        omega
  · refine ⟨C, ?_, hs, he⟩
    intro g mem
    obtain ⟨op, cap⟩ := hC g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_115669

theorem PEqualNP.Outside.L_meta_115669 : ∀ (f : (Fin 4 → Bool) → Bool) (s : ℕ), Monotone f →
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
    (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1 ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
    ∀ x : Fin 4 → Bool, C.eval (List.ofFn x) = f x := by
  rintro f s hf ⟨C, hC, hs, _, he⟩
  exact PEqualNP.Outside.L_meta_115669.main_aux f s hf C hC hs he
