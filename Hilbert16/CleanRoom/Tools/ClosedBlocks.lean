import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedGrouping
import Hilbert16.CleanRoom.Tools.ClosedReplay
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
/-! # The replayed changes with their operations

Grouping a closed pairing by the old changes keeps, for every change, its old
operations and the new operations paired with them. Each replayed change is
read with the stage comparisons at its own operations. Every old change has a
partner, the partners are in order, the prefixes before them are paired, and
every other new change is quiet.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace PairedPaths

variable {α β : Type*} {R : α → β → Prop} {Q : β → Prop}

/-- Every old entry is paired. -/
theorem source_mem {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => intro x hx; simp at hx
  | @pair x y xs ys r _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y, List.mem_cons_self .., r⟩
    · obtain ⟨w, hw, rw⟩ := ih z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, rw⟩
  | @quiet y xs ys q _ ih =>
    intro z hz
    obtain ⟨w, hw, rw⟩ := ih z hz
    exact ⟨w, List.mem_cons_of_mem _ hw, rw⟩

/-- The partners of the old entries, in order: the prefix before each partner
pairs the old prefix, and every new entry which is no partner is quiet. -/
theorem index {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) :
    ∃ σ : ℕ → ℕ, (∀ i j, i < j → j ≤ xs.length → σ i < σ j) ∧ σ xs.length = ys.length ∧
      (∀ i (hi : i < xs.length), ∃ hj : σ i < ys.length, R xs[i] ys[σ i]) ∧
      (∀ i ≤ xs.length, PairedPaths R Q (xs.take i) (ys.take (σ i))) ∧
      (∀ j (hj : j < ys.length), (∀ i < xs.length, σ i ≠ j) → Q ys[j]) := by
  induction h with
  | nil =>
    refine ⟨fun _ => 0, fun i j _ hj => ?_, rfl, fun i hi => ?_, fun i _ => ?_, fun j hj => ?_⟩
    · simp only [List.length_nil] at hj
      omega
    · simp at hi
    · simpa using PairedPaths.nil
    · simp at hj
  | @pair x y xs ys r _ ih =>
    obtain ⟨σ, mono, last, rel, pre, qu⟩ := ih
    let τ : ℕ → ℕ := fun
      | 0 => 0
      | i+1 => σ i + 1
    have τ0 : τ 0 = 0 := rfl
    have τs (i : ℕ) : τ (i+1) = σ i + 1 := rfl
    refine ⟨τ, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
      rw [τs]
      cases i with
      | zero => rw [τ0]; omega
      | succ i =>
        rw [τs]
        have := mono i j (by omega) (by simpa using hj)
        omega
    · show σ xs.length + 1 = ys.length + 1
      rw [last]
    · intro i hi
      cases i with
      | zero => exact ⟨show 0 < ys.length + 1 by omega, r⟩
      | succ i =>
        obtain ⟨hj, rr⟩ := rel i (by simpa using hi)
        exact ⟨show σ i + 1 < ys.length + 1 by omega, rr⟩
    · intro i hi
      cases i with
      | zero => exact .nil
      | succ i => exact .pair r (pre i (by simpa using hi))
    · intro j hj ne
      cases j with
      | zero => exact absurd τ0 (ne 0 (by simp))
      | succ j =>
        refine qu j (by simpa using hj) fun i hi eq => ne (i+1) (by simpa using hi) ?_
        rw [τs, eq]
  | @quiet y xs ys q _ ih =>
    obtain ⟨σ, mono, last, rel, pre, qu⟩ := ih
    refine ⟨fun i => σ i + 1, fun i j hij hj => show σ i + 1 < σ j + 1 by have := mono i j hij hj; omega,
      show σ xs.length + 1 = ys.length + 1 by rw [last], ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨hj, rr⟩ := rel i hi
      exact ⟨show σ i + 1 < ys.length + 1 by omega, rr⟩
    · intro i hi
      exact .quiet q (pre i hi)
    · intro j hj ne
      cases j with
      | zero => exact q
      | succ j => exact qu j (by simpa using hj) fun i hi eq => ne i hi (show σ i + 1 = j + 1 by rw [eq])

/-- Paired entries of the same kind give lists of the same length of kinds. -/
theorem filterMap_length {γ δ : Type*} {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys)
    (f : α → Option γ) (g : β → Option δ) (pair : ∀ x y, R x y → (f x).isSome = (g y).isSome)
    (quiet : ∀ y, Q y → g y = none) : (xs.filterMap f).length = (ys.filterMap g).length := by
  induction h with
  | nil => rfl
  | @pair x y xs ys r _ ih =>
    have e := pair x y r
    cases hf : f x <;> cases hg : g y
    · rw [List.filterMap_cons_none hf, List.filterMap_cons_none hg]
      exact ih
    · simp [hf, hg] at e
    · simp [hf, hg] at e
    · rw [List.filterMap_cons_some hf, List.filterMap_cons_some hg, List.length_cons,
        List.length_cons, ih]
  | @quiet y xs ys q _ ih =>
    rw [List.filterMap_cons_none (quiet y q)]
    exact ih

/-- The partners alone, in order: they pair the old entries one for one, and
any reading which ignores the quiet entries reads the same. -/
theorem subsequence {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys) :
    ∃ zs : List β, List.Forall₂ R xs zs ∧ ∀ {δ : Type} (g : β → Option δ), (∀ y, Q y → g y = none) →
      ys.filterMap g = zs.filterMap g := by
  induction h with
  | nil => exact ⟨[], .nil, fun _ _ => rfl⟩
  | @pair x y xs ys r _ ih =>
    obtain ⟨zs, fa, eq⟩ := ih
    refine ⟨y :: zs, .cons r fa, fun g hg => ?_⟩
    simp only [List.filterMap_cons, eq g hg]
  | @quiet y xs ys q _ ih =>
    obtain ⟨zs, fa, eq⟩ := ih
    exact ⟨zs, fa, fun g hg => by rw [List.filterMap_cons_none (hg y q), eq g hg]⟩

/-- Choose a witness for every new entry. -/
theorem choose {γ : Type*} {R' : α → γ × β → Prop} {Q' : γ × β → Prop}
    {xs : List α} {ys : List β} (h : PairedPaths R Q xs ys)
    (pair : ∀ x y, R x y → ∃ c, R' x (c, y)) (quiet : ∀ y, Q y → ∃ c, Q' (c, y)) :
    ∃ cs : List γ, cs.length = ys.length ∧ PairedPaths R' Q' xs (cs.zip ys) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @pair x y xs ys r _ ih =>
    obtain ⟨cs, len, rest⟩ := ih
    obtain ⟨c, hc⟩ := pair x y r
    exact ⟨c :: cs, by simp [len], .pair hc rest⟩
  | @quiet y xs ys q _ ih =>
    obtain ⟨cs, len, rest⟩ := ih
    obtain ⟨c, hc⟩ := quiet y q
    exact ⟨c :: cs, by simp [len], .quiet hc rest⟩

end PairedPaths

/-! ## Lists of blocks -/

/-- Blocks which spell their entries read the entries. -/
theorem flatMap_of_zip {γ β δ : Type*} (F : γ → List δ) (ib : β → δ) :
    ∀ (ds : List γ) (ybs : List (List β)), ds.length = ybs.length →
      (∀ dy ∈ ds.zip ybs, dy.2.map ib = F dy.1) → ds.flatMap F = ybs.flatten.map ib
  | [], [], _, _ => rfl
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len
  | d :: ds, yb :: ybs, len, h => by
    rw [List.flatMap_cons, List.flatten_cons, List.map_append, ← h (d, yb) (by simp),
      flatMap_of_zip F ib ds ybs (by simpa using len) (fun dy hdy => h dy (by simp [hdy]))]

/-- The entry of a block inside the joined list. -/
theorem flatten_take_getElem? {β : Type*} (xbs : List (List β)) {i : ℕ} (hi : i < xbs.length)
    {r : ℕ} (hr : r < xbs[i].length) :
    xbs.flatten[(xbs.take i).flatten.length + r]? = some xbs[i][r] := by
  have split : xbs.flatten = (xbs.take i).flatten ++ (xbs[i] ++ (xbs.drop (i+1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop i xbs]
    rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons]
  rw [split, List.getElem?_append_right (l₁ := (xbs.take i).flatten) (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hr, List.getElem?_eq_getElem hr]

private theorem take_zip' {α β : Type*} (l : List α) (l' : List β) (i : ℕ) :
    (l.zip l').take i = (l.take i).zip (l'.take i) :=
  List.take_zipWith

/-! ## The grouping by blocks -/

private theorem changes_nil' {M K : ℕ} (cs : List (Change M K))
    (h : [] = cs.flatMap Change.instructions) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    rw [List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 c.instructions_ne_nil

section Blocks

variable {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
  {R : Position source (X.n+X.k) → Position source (D.n+D.k) → Prop}
  {Q : Position source (D.n+D.k) → Prop}
  {xs₀ : List (Position source (X.n+X.k))} {ys₀ : List (Position source (D.n+D.k))}

/-- Outside the front run, old operations none of which opens are paired
consecutively; the pairs are kept. -/
theorem ClosedPairs.take_blocks {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      Closed g t → g.FrontRoom → p.StepVia s x y g t → x.before.d = y.before.d → R x y) :
    ∀ (l rest : List Instruction) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairs p s false last xs ys → (∀ i ∈ l, ¬ i.Opens) →
      xs.map Position.instruction = l ++ rest →
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R (xs.take l.length) ys₁ ∧
        (xs.drop l.length).map Position.instruction = rest ∧
        ClosedPairs p s false last (xs.drop l.length) ys₂
  | [], _, _, ys, _, _, h, _, eq => ⟨[], ys, rfl, .nil, by simpa using eq, h⟩
  | _ :: _, _, _, _, _, _, .nil, _, eq => by simp at eq
  | i :: l, rest, _, _, hx, hy, .pair g t cl rm _ _ st nm more, nopen, eq => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
    obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairs.take_blocks pairR l rest
      (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) more
      (fun j hj => nopen j (List.mem_cons_of_mem _ hj)) eq.2
    exact ⟨_ :: ys₁, ys₂, rfl,
      .cons (pairR _ (hx (List.mem_cons_self ..)) _ (hy (List.mem_cons_self ..)) g t cl rm st (nm rfl)) fa,
      map, pairs⟩
  | i :: l, rest, _, _, _, _, .quiet _ placed _, nopen, eq => by
    rcases placed rfl with h | ⟨_, h⟩ | ⟨x, xs', hxs, op⟩
    · exact Bool.noConfusion h
    · subst h
      simp at eq
    · subst hxs
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at eq
      exact absurd (eq.1 ▸ op) (nopen i (List.mem_cons_self ..))

/-- A closed pairing past its front run whose old operations are those of a
list of changes, cut into blocks: the old operations of each change, paired with
consecutive new ones, and single quiet new operations between. -/
theorem ClosedPairs.blocks {M K : ℕ} {last : Bool}
    (pairR : ∀ x ∈ xs₀, ∀ y ∈ ys₀, ∀ (g : Retention x.before y.before) (t : ℕ → ℕ),
      Closed g t → g.FrontRoom → p.StepVia s x y g t → x.before.d = y.before.d → R x y)
    (quietQ : ∀ y ∈ ys₀, p.quietWithNames y.instruction → Q y) :
    ∀ (N : ℕ) (cs : List (Change M K)) {xs : List (Position source (X.n+X.k))}
      {ys : List (Position source (D.n+D.k))}, ys.length + xs.length ≤ N → xs ⊆ xs₀ → ys ⊆ ys₀ →
      ClosedPairs p s false last xs ys → xs.map Position.instruction = cs.flatMap Change.instructions →
      ∃ (xbs : List (List (Position source (X.n+X.k)))) (ybs : List (List (Position source (D.n+D.k)))),
        xs = xbs.flatten ∧ ys = ybs.flatten ∧ xbs.length = cs.length ∧
        PairedPaths (fun (cx : Change M K × List (Position source (X.n+X.k))) yb =>
            cx.2.map Position.instruction = cx.1.instructions ∧ List.Forall₂ R cx.2 yb)
          (fun yb => ∃ y, yb = [y] ∧ Q y) (cs.zip xbs) ybs := by
  intro N
  induction N with
  | zero =>
    intro cs xs ys size _ _ h eq
    cases h with
    | nil =>
      rw [changes_nil' cs eq]
      exact ⟨[], [], rfl, rfl, rfl, .nil⟩
    | quiet => simp at size
    | pair => simp at size
  | succ N ih =>
    intro cs xs ys size hx hy h eq
    cases h with
    | nil =>
      rw [changes_nil' cs eq]
      exact ⟨[], [], rfl, rfl, rfl, .nil⟩
    | @quiet _ _ _ _ _ _ _ y _ ys' _ _ e _ rest =>
      obtain ⟨xbs, ybs, hxs, hys, len, pp⟩ := ih cs
        (by simp only [List.length_cons] at size; omega) hx
        (fun _ h => hy (List.mem_cons_of_mem _ h)) rest eq
      refine ⟨xbs, [y] :: ybs, hxs, by rw [List.flatten_cons, ← hys]; rfl, len,
        .quiet ⟨y, rfl, quietQ _ (hy (List.mem_cons_self ..)) e⟩ pp⟩
    | @pair _ _ _ _ _ _ _ x y xs' ys' g t cl rm _ _ st nm rest =>
      cases cs with
      | nil => simp at eq
      | cons c cs' =>
        obtain ⟨h₀, tl, hc⟩ := List.exists_cons_of_ne_nil c.instructions_ne_nil
        rw [List.flatMap_cons, hc, List.map_cons, List.cons_append, List.cons.injEq] at eq
        have nopen : ∀ i ∈ tl, ¬ i.Opens := fun i hi => c.tail_not_opens i (by rw [hc]; exact hi)
        obtain ⟨ys₁, ys₂, rfl, fa, map, pairs⟩ := ClosedPairs.take_blocks pairR tl _
          (fun _ h => hx (List.mem_cons_of_mem _ h)) (fun _ h => hy (List.mem_cons_of_mem _ h)) rest
          nopen eq.2
        obtain ⟨xbs, ybs, hxs, hys, len, pp⟩ := ih cs'
          (by simp only [List.length_cons, List.length_append, List.length_drop] at size ⊢; omega)
          (fun _ h => hx (List.mem_cons_of_mem _ (List.mem_of_mem_drop h)))
          (fun _ h => hy (List.mem_cons_of_mem _ (List.mem_append_right _ h))) pairs map
        have instr : (x :: xs'.take tl.length).map Position.instruction = c.instructions := by
          rw [hc, List.map_cons, eq.1, List.map_take, eq.2,
            List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        refine ⟨(x :: xs'.take tl.length) :: xbs, (y :: ys₁) :: ybs, ?_, ?_, by simp [len],
          .pair ⟨instr, .cons (pairR x (hx (List.mem_cons_self ..)) y (hy (List.mem_cons_self ..))
            g t cl rm st (nm rfl)) fa⟩ pp⟩
        · rw [List.flatten_cons, ← hxs, List.cons_append, List.take_append_drop]
        · rw [List.flatten_cons, ← hys, List.cons_append]

end Blocks

/-! ## The replay of the blocks -/

/-- Every block of a change is replayed as a change with the same literal
operations, and every quiet block as a quiet change. -/
theorem replay_blocks {m k e M K : ℕ} (f : Fin k ↪o Fin K) {α β : Type*} {R : α → β → Prop}
    {Q : β → Prop} (ia : α → Instruction) (ib : β → Instruction)
    (lift : ∀ x y, R x y → LiftedInstruction source e M K (ia x) (ib y))
    (quiet : ∀ y, Q y → Instruction.QuietIn M K (ib y))
    {cs : List (Change m k)} {xbs : List (List α)} {ybs : List (List β)}
    (blocks : PairedPaths (fun (cx : Change m k × List α) yb =>
        cx.2.map ia = cx.1.instructions ∧ List.Forall₂ R cx.2 yb)
      (fun yb => ∃ y, yb = [y] ∧ Q y) (cs.zip xbs) ybs) :
    ∃ ds : List (Change M K), ds.length = ybs.length ∧
      PairedPaths (fun (cx : Change m k × List α) (dy : Change M K × List β) =>
          LiftedReplay source e f cx.1 dy.1 ∧ cx.2.map ia = cx.1.instructions ∧
            dy.2.map ib = dy.1.instructions ∧ List.Forall₂ R cx.2 dy.2)
        (fun dy => dy.1.Quiet ∧ dy.2.map ib = dy.1.instructions ∧ ∃ y, dy.2 = [y] ∧ Q y)
        (cs.zip xbs) (ds.zip ybs) := by
  apply blocks.choose
  · rintro ⟨c, xb⟩ yb ⟨hc, fa⟩
    have head : List.Forall₂ (LiftedInstruction source e M K) c.instructions (yb.map ib) := by
      rw [← hc, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact fa.imp lift
    obtain ⟨d, hd, pair⟩ := c.replay_lifted_change f _ head
    exact ⟨d, pair, hc, hd.symm, fa⟩
  · rintro yb ⟨y, rfl, q⟩
    obtain ⟨c, hc, qc⟩ := quiet y q
    exact ⟨c, qc, by rw [hc]; rfl, y, rfl, q⟩

/-- The blocks of a replayed list read with indices: the partner of each old
change, the pairs of their operations at the same offsets, the paired
prefixes, and the quiet changes which are no partner. -/
theorem blocks_index {α β γ δ ι : Type*} (ia : α → ι) (ib : β → ι) (Fc : γ → List ι)
    (Fd : δ → List ι) {Rc : γ → δ → Prop} {Qd : δ → Prop} {R : α → β → Prop} {Q : β → Prop}
    {cs : List γ} {xbs : List (List α)} {ds : List δ} {ybs : List (List β)}
    (lx : xbs.length = cs.length) (ly : ds.length = ybs.length)
    (h : PairedPaths (fun (cx : γ × List α) (dy : δ × List β) =>
        Rc cx.1 dy.1 ∧ cx.2.map ia = Fc cx.1 ∧ dy.2.map ib = Fd dy.1 ∧ List.Forall₂ R cx.2 dy.2)
      (fun dy => Qd dy.1 ∧ dy.2.map ib = Fd dy.1 ∧ ∃ y, dy.2 = [y] ∧ Q y) (cs.zip xbs) (ds.zip ybs)) :
    ∃ σ : ℕ → ℕ, (∀ i j, i < j → j ≤ cs.length → σ i < σ j) ∧ σ cs.length = ds.length ∧
      (∀ i (hi : i < cs.length), ∃ hj : σ i < ds.length, Rc cs[i] ds[σ i] ∧
        ∀ r < (Fc cs[i]).length, ∃ x y, xbs.flatten[((cs.take i).flatMap Fc).length + r]? = some x ∧
          ybs.flatten[((ds.take (σ i)).flatMap Fd).length + r]? = some y ∧ R x y) ∧
      (∀ i ≤ cs.length, PairedPaths Rc Qd (cs.take i) (ds.take (σ i))) ∧
      (∀ j (hj : j < ds.length), (∀ i < cs.length, σ i ≠ j) → Qd ds[j] ∧
        ∃ y, ybs.flatten[((ds.take j).flatMap Fd).length]? = some y ∧ Fd ds[j] = [ib y] ∧ Q y) := by
  obtain ⟨σ, mono, last, rel, pre, qu⟩ := h.index
  have zx : (cs.zip xbs).length = cs.length := by simp [lx]
  have zy : (ds.zip ybs).length = ds.length := by simp [ly]
  -- every old block spells its change, every new block its change
  have oldSpell : ∀ cx ∈ cs.zip xbs, cx.2.map ia = Fc cx.1 := by
    intro cx hcx
    obtain ⟨_, _, r⟩ := h.source_mem cx hcx
    exact r.2.1
  have newSpell : ∀ dy ∈ ds.zip ybs, dy.2.map ib = Fd dy.1 := by
    intro dy hdy
    rcases h.target_mem dy hdy with q | ⟨_, _, r⟩
    · exact q.2.1
    · exact r.2.2.1
  have oldOffset (i : ℕ) : ((cs.take i).flatMap Fc).length = (xbs.take i).flatten.length := by
    rw [flatMap_of_zip Fc ia (cs.take i) (xbs.take i) (by simp [lx])
      (fun cx hcx => oldSpell cx (by rw [← take_zip'] at hcx; exact List.mem_of_mem_take hcx)),
      List.length_map]
  have newOffset (j : ℕ) : ((ds.take j).flatMap Fd).length = (ybs.take j).flatten.length := by
    rw [flatMap_of_zip Fd ib (ds.take j) (ybs.take j) (by simp [ly])
      (fun dy hdy => newSpell dy (by rw [← take_zip'] at hdy; exact List.mem_of_mem_take hdy)),
      List.length_map]
  refine ⟨σ, fun i j hij hj => mono i j hij (by rw [zx]; exact hj), by rw [← zx, last, zy], ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (cs.zip xbs).length := by rw [zx]; exact hi
    obtain ⟨hj', r⟩ := rel i hi'
    have hj : σ i < ds.length := by rw [← zy]; exact hj'
    have hx : i < xbs.length := by rw [lx]; exact hi
    have hy : σ i < ybs.length := by rw [← ly]; exact hj
    simp only [List.getElem_zip] at r
    obtain ⟨rc, sx, sy, fa⟩ := r
    refine ⟨hj, rc, fun t ht => ?_⟩
    have tx : t < xbs[i].length := by
      rw [← List.length_map (f := ia), sx]
      exact ht
    have ty : t < ybs[σ i].length := by
      rw [← fa.length_eq]
      exact tx
    refine ⟨xbs[i][t], ybs[σ i][t], ?_, ?_, ?_⟩
    · rw [oldOffset]
      exact flatten_take_getElem? xbs hx tx
    · rw [newOffset]
      exact flatten_take_getElem? ybs hy ty
    · have read := (List.forall₂_iff_get.mp fa).2 t tx ty
      simpa only [List.get_eq_getElem] using read
  · intro i hi
    have hi' : i ≤ (cs.zip xbs).length := by rw [zx]; exact hi
    have taken := (pre i hi').map Prod.fst Prod.fst (R' := Rc) (Q' := Qd)
      (fun _ _ r => r.1) (fun _ q => q.1)
    rwa [List.map_take, List.map_take, List.map_fst_zip (l₁ := cs) (l₂ := xbs) (by omega),
      List.map_fst_zip (l₁ := ds) (l₂ := ybs) (by omega)] at taken
  · intro j hj ne
    have hj' : j < (ds.zip ybs).length := by rw [zy]; exact hj
    have hy : j < ybs.length := by rw [← ly]; exact hj
    have q := qu j hj' fun i hi eq => ne i (by rw [← zx]; exact hi) eq
    simp only [List.getElem_zip] at q
    obtain ⟨qd, spell, y, single, qy⟩ := q
    refine ⟨qd, y, ?_, ?_, qy⟩
    · have one : 0 < ybs[j].length := by rw [single]; simp
      have get := flatten_take_getElem? ybs hy one
      rw [Nat.add_zero] at get
      rw [newOffset]
      exact get.trans (congrArg some (List.getElem_of_eq single one))
    · rw [← spell, single]
      rfl

#print axioms PairedPaths.source_mem
#print axioms PairedPaths.index
#print axioms PairedPaths.filterMap_length
#print axioms PairedPaths.subsequence
#print axioms PairedPaths.choose
#print axioms flatMap_of_zip
#print axioms flatten_take_getElem?
#print axioms ClosedPairs.take_blocks
#print axioms ClosedPairs.blocks
#print axioms replay_blocks
#print axioms blocks_index

end Hilbert16.CleanRoom.Retention
