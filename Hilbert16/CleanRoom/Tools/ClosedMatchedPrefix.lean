import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedPlainComposition
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.UncorrectedFreeAnchors
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # A physical prefix replayed on a closed start

A plain structural prefix ending at a chart with a closed start is replayed
change by change through the pairing of that start. The replayed changes are
structural, keep the added ordinary inputs and carry the extended literal
factors of the old ones, since without quiet stores the changes which stand
between the partners write no name. The start of the replay is closed and
without quiet stores.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The literal factors of a list of changes. -/
def changeLiterals {m k : ℕ} (cs : List (Change m k)) : List (Space m) :=
  (cs.flatMap Change.instructions).flatMap (Instruction.literalExponents m)

theorem changeLiterals_append {m k : ℕ} (xs ys : List (Change m k)) :
    changeLiterals (xs ++ ys) = changeLiterals xs ++ changeLiterals ys := by
  simp [changeLiterals, List.flatMap_append]

theorem changeLiterals_singleton {m k : ℕ} (c : Change m k) :
    changeLiterals [c] = c.instructions.flatMap (Instruction.literalExponents m) := by
  simp [changeLiterals]

private theorem take_succ_getElem {α : Type*} (l : List α) {j : ℕ} (hj : j < l.length) :
    l.take (j+1) = l.take j ++ [l[j]] := by
  rw [List.take_succ, List.getElem?_eq_getElem hj]
  rfl

/-- An operation which writes no name carries no literal factor. -/
theorem Instruction.literalExponents_of_writesSlot {i : Instruction} (h : i.writesSlot = none) (m : ℕ) :
    i.literalExponents m = [] := by
  cases i <;> simp [Instruction.literalExponents, Instruction.writesSlot] at h ⊢

/-- A selection, a cut or a store is structural. -/
theorem Change.quiet_structural {m k : ℕ} {c : Change m k} (h : c.Quiet) : c.Structural := by
  cases c <;> simp_all [Change.Quiet, Change.Structural]

namespace Retention

variable {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ} {q : Retention I J}
  {B : Segment X I E} {C : Segment X J K} {σ : ℕ → ℕ}

/-- The partner of an old change carries its extended literal factors. -/
theorem ReplayedAlong.partner_literals (rep : p.ReplayedAlong s q B C σ) (insertion : p.sameInsertion q)
    {i : ℕ} (hi : i < B.changes.length) (hj : σ i < C.changes.length) :
    changeLiterals [C.changes[σ i]] =
      (changeLiterals [B.changes[i]]).map (extendScaleCoefficient q.node) := by
  obtain ⟨_, _, rel, _, _⟩ := rep
  obtain ⟨_, lifted, steps⟩ := rel i hi
  rw [changeLiterals_singleton, changeLiterals_singleton]
  apply literal_pairs_flatMap
  refine List.forall₂_iff_get.mpr ⟨lifted.1.1.length_eq, ?_⟩
  intro r hr hr'
  obtain ⟨x, y, hx, hy, g, t, _, _, st, _⟩ := steps r hr
  have hcB : B.changes[i]? = some B.changes[i] := List.getElem?_eq_getElem hi
  have hcC : C.changes[σ i]? = some C.changes[σ i] := List.getElem?_eq_getElem hj
  have inB := B.instruction_inside hcB (Nat.le_add_right _ r) (by rw [B.boundary_succ hcB]; omega)
  have inC := C.instruction_inside hcC (Nat.le_add_right _ r) (by rw [C.boundary_succ hcC]; omega)
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hr] at inB
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem hr'] at inC
  have ex : E.instructions[B.boundary i + r]? = some x.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hx]
    rfl
  have ey : K.instructions[C.boundary (σ i) + r]? = some y.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hy]
    rfl
  rw [ex] at inB
  rw [ey] at inC
  have xi : B.changes[i].instructions[r] = x.instruction := (Option.some.inj inB).symm
  have yi : C.changes[σ i].instructions[r] = y.instruction := (Option.some.inj inC).symm
  have hxm : x ∈ E.path := List.mem_of_getElem? hx
  have hym : y ∈ K.path := List.mem_of_getElem? hy
  have oldArity := (E.before_earlier hxm).current.choose.symm.trans B.earlier.current.choose
  have newArity := (K.before_earlier hym).current.choose.symm.trans C.earlier.current.choose
  have key := st.2.2.1.literals_cast oldArity newArity q.node (st.2.1.1.trans insertion.1.symm)
  rw [← xi, ← yi] at key
  exact key

/-- Without quiet stores, a change which is no partner carries no literal factor. -/
theorem ReplayedAlong.quiet_literals (rep : p.ReplayedAlong s q B C σ) (quiet : p.NoQuietStores)
    {j : ℕ} (hj : j < C.changes.length) (none : ∀ i < B.changes.length, σ i ≠ j) :
    changeLiterals [C.changes[j]] = [] := by
  obtain ⟨_, _, _, _, nonpartner⟩ := rep
  obtain ⟨_, y, hy, instrs, quietY⟩ := nonpartner j hj none
  have w := quiet y (List.mem_of_getElem? hy) quietY
  rw [changeLiterals_singleton, instrs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact Instruction.literalExponents_of_writesSlot w _

/-- Without quiet stores, the replayed changes carry exactly the extended
literal factors of the old changes. -/
theorem ReplayedAlong.literalFactors (rep : p.ReplayedAlong s q B C σ) (insertion : p.sameInsertion q)
    (quiet : p.NoQuietStores) :
    C.literalFactors = B.literalFactors.map (extendScaleCoefficient q.node) := by
  have mono := rep.1
  have last := rep.2.1
  have key : ∀ j ≤ C.changes.length, ∃ i ≤ B.changes.length,
      changeLiterals (C.changes.take j) =
        (changeLiterals (B.changes.take i)).map (extendScaleCoefficient q.node) ∧
      ∀ l < B.changes.length, (σ l < j ↔ l < i) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨0, Nat.zero_le _, by simp [changeLiterals], fun l _ => by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨i, hi, eq, iff⟩ := ih (by omega)
      have hjlt : j < C.changes.length := by omega
      by_cases hp : ∃ l < B.changes.length, σ l = j
      · obtain ⟨l, hl, hσ⟩ := hp
        subst hσ
        have hli : l = i := by
          have h1 : ¬ l < i := fun h => by have := (iff l hl).mpr h; omega
          rcases Nat.lt_or_ge i l with h | h
          · have hiB : i < B.changes.length := by omega
            have lt := mono i l h hl.le
            have := (iff i hiB).mp lt
            omega
          · omega
        rw [← hli] at eq iff
        refine ⟨l+1, hl, ?_, ?_⟩
        · rw [take_succ_getElem C.changes hjlt, take_succ_getElem B.changes hl, changeLiterals_append,
            changeLiterals_append, List.map_append, eq, rep.partner_literals insertion hl hjlt]
        · intro l' hl'
          constructor
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
            · exact Nat.lt_succ_of_lt ((iff l' hl').mp h)
            · rcases Nat.lt_trichotomy l' l with c | c | c
              · exact Nat.lt_succ_of_lt c
              · omega
              · have := mono l l' c hl'.le
                omega
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
            · exact Nat.lt_succ_of_lt ((iff l' hl').mpr h)
            · subst h
              omega
      · refine ⟨i, hi, ?_, ?_⟩
        · rw [take_succ_getElem C.changes hjlt, changeLiterals_append,
            rep.quiet_literals quiet hjlt (fun l hl e => hp ⟨l, hl, e⟩), List.append_nil]
          exact eq
        · intro l hl
          rw [← iff l hl]
          constructor
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
            · exact h
            · exact absurd ⟨l, hl, h⟩ hp
          · intro h
            omega
  obtain ⟨i, hi, eq, iff⟩ := key C.changes.length le_rfl
  have hiB : i = B.changes.length := by
    by_contra ne
    have hlt : i < B.changes.length := by omega
    have lt : σ i < C.changes.length := by
      rw [← last]
      exact mono i B.changes.length hlt le_rfl
    have := (iff i hlt).mp lt
    omega
  rw [List.take_length, hiB, List.take_length] at eq
  exact eq

end Retention

namespace InductionCases

variable {X U I : Endpoint source}

/-- The physical prefix replayed on a closed start of its end without quiet
stores, which has no correction when the prefix has none.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,383–401`. -/
theorem closed_matched_physical_prefix_uncorrected (B : Segment X X U) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length) (dim : X.n = U.n)
    (ret : Retention U I) (clock : ℕ → ℕ) (here : ret.FrontStage clock)
    (pairs : Retention.ClosedPairs ret clock true true U.path I.path) (quiet : ret.NoQuietStores) :
    ∃ (I₀ : Endpoint source) (G : Segment X I₀ I), I₀.n = I.n ∧ ret.sameInsertion G.retention ∧
      (∀ c ∈ G.changes, c.Structural) ∧ 0 < G.shape.length ∧
      (∀ j < I₀.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j)) ∧
      (∀ j ∉ range ret.position, ∃ l ∉ range G.retention.position,
        Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ᶠ a in atTop, G.index a = B.index (clock a)) ∧
      ret.AlongFree (fun x => G.input x = B.input (ret.project x)) ∧
      G.literalFactors = B.literalFactors.map (extendScaleCoefficient G.retention.node) ∧
      G.retention.Closed G.clock ∧ G.retention.NoQuietStores ∧
      (Instruction.adjust ∉ B.changes.flatMap Change.instructions →
        Instruction.adjust ∉ G.changes.flatMap Change.instructions) := by
  have pass : ret.Passive := here.2.1
  obtain ⟨J, later, q, t, qclosed, _, insertion, _, tclock, maps, quietQ, replay⟩ :=
    Retention.Closed.replayed_blocks here pairs B
  have compStart : (B.retention.compose q).Closed (B.clock ∘ t) := by
    rw [plain.1, plain.2]
    exact qclosed
  obtain ⟨G, gret, gclock, gearlier, σ, rep⟩ := replay compStart.starts
  have ins : ret.sameInsertion G.retention := by
    rw [gret, plain.1]
    exact insertion
  have count : J.n = I.n := by
    have added := ins.2.2.2
    change J.n - X.n = I.n - U.n at added
    have oldDim : X.n ≤ J.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding G.retention.ordinary
    have newDim : U.n ≤ I.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding ret.ordinary
    omega
  have pairsCG := rep.2.2.2.1 B.changes.length le_rfl
  rw [List.take_length, rep.2.1, List.take_length] at pairsCG
  have struct : ∀ c ∈ G.changes, c.Structural := by
    have all : ∀ (xs : List (Change X.m X.k)) (ys : List (Change J.m J.k)),
        Retention.PairedPaths (LiftedReplay source (I.n-U.n) q.free) Change.Quiet xs ys →
        (∀ c ∈ xs, c.Structural) → ∀ d ∈ ys, d.Structural := by
      intro xs ys h
      induction h with
      | nil => intro _ d hd; simp at hd
      | pair r _ ih =>
        intro hx d hd
        rcases List.mem_cons.mp hd with h | hd
        · rw [h]
          exact r.1.2.2.2.1.mp (hx _ (List.mem_cons.mpr (Or.inl rfl)))
        · exact ih (fun c hc => hx c (List.mem_cons.mpr (Or.inr hc))) d hd
      | quiet e _ ih =>
        intro hx d hd
        rcases List.mem_cons.mp hd with h | hd
        · rw [h]
          exact Change.quiet_structural e
        · exact ih hx d hd
    exact all _ _ pairsCG structural
  have active' : 0 < G.shape.length := by
    have st := rep.structural (le_refl B.changes.length)
    rw [rep.2.1] at st
    unfold Segment.structuralIndex at st
    rw [List.take_length, List.take_length] at st
    unfold Segment.shape at active ⊢
    omega
  have keep : ∀ j < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j) := by
    have added : J.n - X.n = I.n - U.n := ins.2.2.2
    have all : ∀ (xs : List (Change X.m X.k)) (ys : List (Change J.m J.k)),
        Retention.PairedPaths (LiftedReplay source (I.n-U.n) q.free) Change.Quiet xs ys →
        ∀ d ∈ ys, ∀ j < I.n-U.n, ∀ sh, d.shape = some sh → sh.keeps (.ordinary j) (.ordinary j) := by
      intro xs ys h
      induction h with
      | nil => intro d hd; simp at hd
      | pair r _ ih =>
        intro d hd
        rcases List.mem_cons.mp hd with h | hd
        · rw [h]
          exact r.1.2.2.2.2.2
        · exact ih d hd
      | quiet e _ ih =>
        intro d hd
        rcases List.mem_cons.mp hd with h | hd
        · rw [h]
          intro j _ sh hs
          rw [Change.shape_of_quiet e] at hs
          cases hs
        · exact ih d hd
    intro j hj sh hsh
    obtain ⟨d, hd, hs⟩ := List.mem_filterMap.mp hsh
    exact all _ _ pairsCG d hd j (by omega) sh hs
  have trace := G.replayed_addedTrace_of_retention ret B.sameFree pass ins
    (Change.structural_preserves_free G.changes struct) keep
  have time : ∀ᶠ a in atTop, G.index a = B.index (clock a) := by
    filter_upwards [tclock] with a h
    change G.clock (J.indexAt I G.earlier a) = B.clock (X.indexAt U B.earlier (clock a))
    rw [gclock, gearlier, plain.2]
    exact h
  have along : ret.AlongFree (fun x => G.input x = B.input (ret.project x)) := by
    intro W
    filter_upwards [maps W] with a cmp free
    exact (cmp free).mono fun x hx => by
      change G.retention.project (J.inputAt I G.earlier x) =
        B.retention.project (X.inputAt U B.earlier (ret.project x))
      rw [gret, gearlier, Retention.compose_project, Function.comp_apply, hx]
  have nodeEq : G.retention.node = q.node := by
    rw [gret, plain.1]
    rfl
  have literal : G.literalFactors = B.literalFactors.map (extendScaleCoefficient G.retention.node) := by
    rw [nodeEq]
    exact rep.literalFactors insertion quiet
  have closedG : G.retention.Closed G.clock := by
    rw [gret, gclock]
    exact compStart
  have quietG : G.retention.NoQuietStores := by
    rw [gret, plain.1]
    exact quietQ quiet
  exact ⟨J, G, count, ins, struct, active', keep, trace, time, along, literal, closedG, quietG,
    fun no => Retention.PairedPaths.no_adjust_lifted pairsCG no⟩

/-- The physical prefix replayed on a closed start of its end without quiet
stores: the closed analogue of `matched_physical_prefix_with_factors`.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,383–401`. -/
theorem closed_matched_physical_prefix (B : Segment X X U) (plain : B.Plain)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length) (dim : X.n = U.n)
    (ret : Retention U I) (clock : ℕ → ℕ) (here : ret.FrontStage clock)
    (pairs : Retention.ClosedPairs ret clock true true U.path I.path) (quiet : ret.NoQuietStores) :
    ∃ (I₀ : Endpoint source) (G : Segment X I₀ I), I₀.n = I.n ∧ ret.sameInsertion G.retention ∧
      (∀ c ∈ G.changes, c.Structural) ∧ 0 < G.shape.length ∧
      (∀ j < I₀.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary j) (.ordinary j)) ∧
      (∀ j ∉ range ret.position, ∃ l ∉ range G.retention.position,
        Change.preserves G.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ᶠ a in atTop, G.index a = B.index (clock a)) ∧
      ret.AlongFree (fun x => G.input x = B.input (ret.project x)) ∧
      G.literalFactors = B.literalFactors.map (extendScaleCoefficient G.retention.node) ∧
      G.retention.Closed G.clock ∧ G.retention.NoQuietStores := by
  obtain ⟨J, G, count, ins, struct, active', keep, trace, time, along, literal, closedG, quietG, _⟩ :=
    closed_matched_physical_prefix_uncorrected B plain structural active dim ret clock here pairs quiet
  exact ⟨J, G, count, ins, struct, active', keep, trace, time, along, literal, closedG, quietG⟩

end InductionCases

#print axioms Retention.ReplayedAlong.literalFactors
#print axioms InductionCases.closed_matched_physical_prefix_uncorrected
#print axioms InductionCases.closed_matched_physical_prefix

end Hilbert16.CleanRoom
