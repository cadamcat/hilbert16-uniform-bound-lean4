import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedCoarseFloor
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedBoundedLift
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.FrontCompositeAlignment
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.MatchedStructuralDimensions
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PaddedKeepsSlices
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StartRoomAlongWith
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # The coarse mode of the bounded case at the end of the fixed prefix

The lift of the visible center at bounded transverse ratio is the same in every
mode. In the coarse mode either the original leading monomial is already
negligible along the clock of the lift, which is the immediate coarse exit, or it
is not. Then the leading monomial at the end is the original one along the clock
times a power of a factor comparable with the hit scale. The hit scale is visible
against the inherited floor, since it bounds the samples of the center from above
and these are visible against a floor which is a power of the inherited one. So
the leading monomial at the end is not negligible, the end is not a unit, and the
reading at the end exits either to the smaller dimension or to a smaller
directional order with the inherited floor. What remains is to compose the
smaller family with the fixed prefix. Source: `05-elimination.tex:750–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- A sequence whose power is bounded below by a multiple of a power of the floor
is visible. -/
theorem visible_of_pow_lower {δ : NumericalWidth} {h : ℕ → ℝ} {L K : ℕ} (hL : 0 < L) {c : ℝ}
    (hc : 0 < c) (lower : ∀ᶠ a in atTop, c * δ.value a ^ K ≤ |h a| ^ L) : Visible δ h := by
  refine ⟨K+1, Nat.succ_pos K, ?_⟩
  filter_upwards [lower, δ.tends_zero.eventually (ge_mem_nhds (lt_min hc one_pos))] with a ha hδ
  have pos := δ.positive a
  by_contra! hlt
  have h1 : |h a| ^ L < (δ.value a ^ (K+1)) ^ L := pow_lt_pow_left₀ hlt (abs_nonneg _) hL.ne'
  have h2 : (δ.value a ^ (K+1)) ^ L ≤ δ.value a ^ (K+1) :=
    pow_le_of_le_one (pow_nonneg pos.le _) (pow_le_one₀ pos.le (hδ.trans (min_le_right _ _))) hL.ne'
  have h3 : δ.value a ^ (K+1) ≤ c * δ.value a ^ K := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_right (hδ.trans (min_le_left _ _)) (pow_nonneg pos.le K)
  linarith

/-- A sequence at least half of a visible one is visible. -/
theorem Visible.of_le_two_mul {δ : NumericalWidth} {h μ : ℕ → ℝ} (vis : Visible δ h)
    (le : ∀ᶠ a in atTop, |h a| ≤ 2 * |μ a|) : Visible δ μ := by
  obtain ⟨N, _, lower⟩ := vis
  refine ⟨N+1, Nat.succ_pos N, ?_⟩
  filter_upwards [lower, le, δ.tends_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with a hb hle hδ
  have pos := δ.positive a
  rw [pow_succ]
  calc δ.value a ^ N * δ.value a ≤ |h a| * (1/2) := mul_le_mul hb hδ pos.le (abs_nonneg _)
    _ ≤ |μ a| := by linarith

/-- In the coarse mode the floor of the center is at least a power of the inherited
floor along the clock of the center. -/
theorem floorChoice.coarse_lower {δ : NumericalWidth} {s : ℕ → ℕ} {w : ℕ → ℝ} {θ : NumericalWidth}
    (h : floorChoice (.coarse δ) s w θ) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, δ.value (s a) ^ K ≤ θ.value a := by
  rcases h with ⟨eqθ, zero | ⟨δ₀, _, mode, vis⟩⟩ | ⟨⟨δ₀, mode, eqθ⟩, _⟩
  · cases zero
  · have e : δ = δ₀ := by
      rcases mode with h | h
      · cases h
      · exact Mode.coarse.inj h
    obtain ⟨K, hK, lower⟩ := vis
    refine ⟨K, hK, lower.mono fun a ha => ?_⟩
    rw [eqθ a, e]
    exact ha
  · have e : δ = δ₀ := by
      rcases mode with h | h
      · cases h
      · exact Mode.coarse.inj h
    subst e
    exact ⟨1, one_pos, Eventually.of_forall fun a => by simp [eqθ]⟩

section leaves

variable (origin : RootCertificate P A)
variable (Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop)

/-- The front copy of a bounded lift which moves all its records: the same old
chart, the start selected and corrected in front on its inserted ordinary inputs
and its added free inputs, every later correction of the start leaving them, the
changes replayed at the readings, and every reading of the lift on the copy along
a selection of its hits; the copy reads its start exactly. On the inserted
ordinary inputs this is `front_bounded_lift`.
Source: `05-elimination.tex:84–98,233–262,383–401,750–803`. -/
def FrontRecordsCopy : Prop :=
  available origin → ∀ (X W' U' D : Endpoint origin.prepared) (i : Fin (X.d+1)) (p : ℕ) (C : Segment X X W')
    (receipt : RegularPrefixReceipt C i p) (VV : Segment W' U' D) (r : ℕ) (M : Layout VV 0 r)
    (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ),
    VV.retention.Closed VV.clock → VV.StoredStart →
    BoundedTaylorReading D (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots) p →
    PrefixInvariant VV profile ρ (p-1) →
    M.Bounds (VV.hitScale ρ) (p-1) (profile.powers profile.shape.length) none →
    (∀ a, 0 < VV.hitScale ρ a) → Tendsto (VV.hitScale ρ) atTop (𝓝 0) →
    VV.KeepsRoom ρ → VV.retention.NoQuietStores →
    ∃ (U'' D' : Endpoint origin.prepared) (VV' : Segment W' U'' D') (M' : Layout VV' 0 r)
      (ok' : M'.Regular) (profile' : PrefixData U'') (ρ' : ℕ → ℝ) (τ : ℕ → ℕ),
      StrictMono τ ∧ U''.instructions = [.select, .adjust] ++ U'.instructions ∧
      U''.StillAfter 2 (fun q : InputPlace => (∃ l < U''.n - W'.n, q = .ordinary l) ∨
        (∃ j ∈ VV'.retention.freshFree, q = .free j)) ∧
      D.SelectedFields D' τ ∧
      (∀ a, VV'.index a = VV.index (τ a)) ∧ (∀ a, VV'.hitScale ρ' a = VV.hitScale ρ (τ a)) ∧
      VV'.retention.Closed VV'.clock ∧ VV'.StoredStart ∧
      Nonempty (BoundedTaylorReading D' (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots) p) ∧
      PrefixInvariant VV' profile' ρ' (p-1) ∧
      M'.Bounds (VV'.hitScale ρ') (p-1) (profile'.powers profile'.shape.length) none ∧
      VV'.KeepsRoom ρ' ∧ VV'.retention.NoQuietStores ∧
      (∃ (c : ℝ) (pw : ℕ), 0 < c ∧
        VV'.retention.StartRoomAlongWith (U''.indexAt D' VV'.earlier) (VV'.hitScale ρ') c pw) ∧
      (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots).val =
        (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots).val ∧
      (∀ (nzD : ¬ (D.slots (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)).core.tree.array.IsZero)
        (nzD' : ¬ (D'.slots (VV'.outputSlot (C.outputSlot i receipt.hits.slots) ok'.1.slots)).core.tree.array.IsZero)
        (a : ℕ), D'.leadingSize _ nzD' a = D.leadingSize _ nzD (τ a)) ∧
      VV'.ReferenceAligned ∧
      (W'.history.chain.cutsKeepSlices → D.history.chain.cutsKeepSlices → D'.history.chain.cutsKeepSlices)

/-- The composition of the smaller family at the end of the fixed bounded prefix
with that prefix: a structural prefix whose only correction follows a selection at
its end and whose first operation does not open, and a regular lift on its closed start, which stores its start, keeps its
room and its start room along its hits, has its bounds in its own scale, and whose
hit scale is visible against the inherited floor along the clock of the prefix,
as is the leading size of the active slot. The start of the lift opens with a selection, is corrected in front on its
records and leaves them after that, and the lift reads its start exactly. The smaller family is the one of the
end of the lift padded with a selection before each correction after its start:
the same chart, whose calculation replays one for one.
Source: `05-elimination.tex:654–656,793–816`. -/
def BoundedCoarseComposition : Prop :=
  available origin → ∀ (X W' U' D : Endpoint origin.prepared) (i : Fin (X.d+1)) (r : ℕ) (δ : NumericalWidth)
    (C : Segment X X W') (receipt : RegularPrefixReceipt C i r) (VV : Segment W' U' D) (q : ℕ)
    (M : Layout VV 0 q) (ok : M.Regular) (profile : PrefixData U') (ρ : ℕ → ℝ),
    1 < r → active X i (.coarse δ) r → (∀ c ∈ C.changes, c.Structural) →
    (∃ A : List Instruction, (∀ q ∈ A, q ≠ .adjust) ∧ (∃ q ∈ A.head?, ¬ q.Opens) ∧
      W'.instructions.drop X.path.length = A ++ [.select, .adjust]) →
    VV.retention.Closed VV.clock → VV.StoredStart → PrefixInvariant VV profile ρ (r-1) →
    M.Bounds (VV.hitScale ρ) (r-1) (profile.powers profile.shape.length) none →
    (∀ a, 0 < VV.hitScale ρ a) → Tendsto (VV.hitScale ρ) atTop (𝓝 0) →
    Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict)) (VV.hitScale ρ) →
    VV.KeepsRoom ρ → VV.retention.NoQuietStores →
    (∃ (c : ℝ) (pw : ℕ), 0 < c ∧
      VV.retention.StartRoomAlongWith (U'.indexAt D VV.earlier) (VV.hitScale ρ) c pw) →
    VV.ReferenceAligned → U'.instructions[0]? = some .select → U'.instructions[1]? = some .adjust →
    1 ≤ (U'.path.drop 2).countP (fun y => y.instruction.isAdjust) →
    U'.StillAfter 2 (fun q : InputPlace => (∃ l < U'.n - W'.n, q = .ordinary l) ∨
      (∃ j ∈ VV.retention.freshFree, q = .free j)) →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      Visible (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict))
        (X.leadingSize i nz ∘ (C.index ∘ VV.index))) →
    (X.history.chain.cutsKeepSlices → (D.padAfter U'.path.length).history.chain.cutsKeepSlices) →
    Coarse (D.padAfter U'.path.length) (VV.outputSlot (C.outputSlot i receipt.hits.slots) ok.1.slots)
      (alongFloor δ (C.index ∘ VV.index) (receipt.hits.strict.comp ok.1.strict)) →
    Coarse X i δ

end leaves

variable {origin : RootCertificate P A}
  {Coarse : ∀ X : Endpoint origin.prepared, Fin (X.d+1) → NumericalWidth → Prop}

/-- The corrections after a position, counted on the path or on the instructions. -/
theorem Endpoint.countP_adjust_path {source : RootCertificate P A} (E : Endpoint source) (j : ℕ) :
    (E.path.drop j).countP (fun y => y.instruction.isAdjust) =
      (E.instructions.drop j).countP Instruction.isAdjust := by
  rw [Endpoint.instructions, ← List.map_drop, List.countP_map]
  rfl

set_option maxHeartbeats 8000000 in
/-- The coarse mode of the bounded case from the immediate coarse exit and the
composition with the fixed prefix, on the front copy of the lift which moves its
records. Source: `05-elimination.tex:750–816`. -/
theorem boundedCoarse_of_composition (fixed : ClosedResidualsFixed origin.prepared)
    (leading : SelectedLeadingWith origin Coarse) (copy : FrontRecordsCopy origin)
    (compose : BoundedCoarseComposition origin Coarse) :
    BoundedCoarseFromCoarse origin Coarse := by
  intro given X i r δ high run Z j l s w θ call seen I E C q L response nz small low smaller
  have positive : ∀ᶠ a in atTop, Z.samples j a ≠ 0 := by
    obtain ⟨K,_,bound⟩ := seen
    exact bound.mono fun a ha => abs_pos.mp ((pow_pos (θ.positive a) K).trans_le ha)
  obtain ⟨K₀,hK₀,often⟩ := small
  obtain ⟨W',U',D,C',receipt,VV,q',M,ok,profile,ρ,Cst,shapeC,closedV,saved,⟨reading⟩,invariant,bounds,positiveV,
    decay,_,roomV,quietV,liftSlices,startV,⟨nzX,nzD,μ,factor,ratio⟩,⟨zIdx,hz,sz,c,hc,lowZ⟩⟩ :=
    call.1.closed_bounded_lift (origin := origin) high run.2.2.1 C response positive nz K₀ hK₀ often given.1 fixed
  let τ := C'.index ∘ VV.index
  have hτ : StrictMono τ := receipt.hits.strict.comp ok.1.strict
  let δ' := alongFloor δ τ hτ
  -- the hit scale is visible against the inherited floor along the clock
  have visH : Visible δ' (VV.hitScale ρ) := by
    obtain ⟨K,_,lowerθ⟩ := seen
    obtain ⟨K',_,lowerδ⟩ := call.2.1.coarse_lower
    apply visible_of_pow_lower (L := 2*l) (K := K'*K) (by have := call.1.2.2.2.1; omega) hc
    filter_upwards [lowZ, hz.tendsto_atTop.eventually lowerθ, hz.tendsto_atTop.eventually lowerδ]
      with a hl hθ hδ
    have hpos := positiveV a
    have eqδ : δ'.value a = δ.value (s (zIdx a)) := by
      change δ.value (C'.index (VV.index a)) = _
      rw [sz a]
    rw [eqδ, abs_of_pos hpos, pow_mul]
    have step : (δ.value (s (zIdx a)) ^ K') ^ K ≤ |Z.samples j (zIdx a)| :=
      (pow_le_pow_left₀ (pow_nonneg (δ.positive _).le _) hδ K).trans hθ
    exact (mul_le_mul_of_nonneg_left step hc.le).trans hl
  -- so is the factor of the leading monomial at the end
  have visμ : Visible δ' μ := by
    apply Visible.of_le_two_mul visH
    filter_upwards [ratio.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with a ha
    have hp := positiveV a
    rw [lt_div_iff₀ hp] at ha
    rw [abs_of_pos hp]
    linarith [le_abs_self (μ a)]
  -- the front copy of the lift which moves its records
  obtain ⟨U'', D', VV', M', ok', profile', ρ', τc, hτc, instrU, stillU, _, indexV, scaleV, closedV', saved',
    ⟨reading'⟩, invariant', bounds', roomV', quietV', startV', _, leadV, alignedV, copySlices⟩ :=
    copy given X W' U' D i r C' receipt VV q' M ok profile ρ closedV saved reading invariant bounds positiveV decay
      roomV quietV
  let τ' := C'.index ∘ VV'.index
  have hτ' : StrictMono τ' := receipt.hits.strict.comp ok'.1.strict
  have eqτ : ∀ a, τ' a = τ (τc a) := fun a => by
    change C'.index (VV'.index a) = C'.index (VV.index (τc a))
    rw [indexV a]
  let δ'' := alongFloor δ τ' hτ'
  have positiveV' : ∀ a, 0 < VV'.hitScale ρ' a := fun a => by
    rw [scaleV a]
    exact positiveV _
  have decay' : Tendsto (VV'.hitScale ρ') atTop (𝓝 0) := by
    have eq : VV'.hitScale ρ' = VV.hitScale ρ ∘ τc := funext scaleV
    rw [eq]
    exact decay.comp hτc.tendsto_atTop
  have visH' : Visible δ'' (VV'.hitScale ρ') := by
    obtain ⟨K, hK, ev⟩ := visH
    refine ⟨K, hK, (hτc.tendsto_atTop.eventually ev).mono fun a ha => ?_⟩
    rw [scaleV a]
    change δ.value (τ' a) ^ K ≤ _
    rw [eqτ a]
    exact ha
  have visμ' : Visible δ'' (μ ∘ τc) := by
    obtain ⟨K, hK, ev⟩ := visμ
    refine ⟨K, hK, (hτc.tendsto_atTop.eventually ev).mono fun a ha => ?_⟩
    change δ.value (τ' a) ^ K ≤ _
    rw [eqτ a]
    exact ha
  -- the start of the copy opens with a selection, is corrected in front and holds a later correction
  have selU : U''.instructions[0]? = some .select := by
    rw [instrU]
    rfl
  have frontU : U''.instructions[1]? = some .adjust := by
    rw [instrU]
    rfl
  have laterU : 1 ≤ (U''.path.drop 2).countP (fun y => y.instruction.isAdjust) := by
    rw [Endpoint.countP_adjust_path U'' 2, instrU,
      show List.drop 2 ([Instruction.select, Instruction.adjust] ++ U'.instructions) = U'.instructions from rfl]
    have ge := (closedV.frontStage_pairs.2).adjusts_ge
    have old : 1 ≤ (W'.path.drop X.path.length).countP (fun y => y.instruction.isAdjust) := by
      obtain ⟨A, _, _, hA⟩ := shapeC
      rw [Endpoint.countP_adjust_path W' X.path.length, hA, List.countP_append]
      simp [Instruction.isAdjust]
    have sub : (W'.path.drop X.path.length).countP (fun y => y.instruction.isAdjust) ≤
        W'.path.countP (fun y => y.instruction.isAdjust) := (List.drop_sublist _ _).countP_le
    have eqU : U'.instructions.countP Instruction.isAdjust = U'.path.countP (fun y => y.instruction.isAdjust) := by
      have h := Endpoint.countP_adjust_path U' 0
      simp only [List.drop_zero] at h
      exact h.symm
    omega
  rcases visible_or_negligible_selection δ'' (X.leadingSize i nzX ∘ τ') with visX | ⟨u, hu, pos₀, negU⟩
  swap
  · -- the immediate coarse exit along a subsequence of the clock of the copy
    exact leading given X i δ (τ' ∘ u) (hτ'.comp hu) (lt_of_le_of_lt (Nat.zero_le _) (hτ' pos₀))
      fun nz' => negU
  have neg : ¬ FloorNegligible δ'' (X.leadingSize i nzX ∘ τ') := visX.not_negligible
  -- the leading monomial at the end of the copy is not negligible
  let e := VV'.outputSlot (C'.outputSlot i receipt.hits.slots) ok'.1.slots
  have liveD : ∀ nz' : ¬ (D'.slots e).core.tree.array.IsZero, ¬ FloorNegligible δ'' (D'.leadingSize e nz') := by
    intro nz'
    refine not_negligible_mul_visible_pow (p := r) neg (fun a => ?_) visμ'
    rw [leadV nzD nz' a, factor (τc a)]
    change X.leadingSize i nzX (C'.index (VV.index (τc a))) * μ (τc a) ^ r =
      X.leadingSize i nzX (τ' a) * μ (τc a) ^ r
    rw [eqτ a]
    rfl
  have askD : FloorNegligible δ'' (D'.samples e) := by
    intro N
    filter_upwards [(negligible_reindex run.1 τ' hτ') N] with a ha
    change ‖D'.samples (VV'.outputSlot (C'.outputSlot i receipt.hits.slots) ok'.1.slots) a‖ ≤ _
    rw [Segment.samples_hit VV' ok'.1 (C'.outputSlot i receipt.hits.slots) a,
      Segment.samples_hit C' receipt.hits i (VV'.index a)]
    exact ha
  have notUnit : ¬ D'.UnitAt e := fun u => by
    obtain ⟨nz', small'⟩ := Endpoint.negligible_leading_of_unit u askD
    exact liveD nz' small'
  rcases reading'.exit high given.1 with impossible | ⟨q₁, hq₀, hq, ord⟩
  · exact (notUnit impossible).elim
  have inner : Coarse (D'.padAfter U''.path.length) e δ'' := by
    have dimW := receipt.dimension
    have dimD := M'.ordinary_dimension_le.1
    rcases dimD.lt_or_eq with less | same
    · exact low D'.n (by omega) (D'.padAfter U''.path.length) rfl e δ'' askD
    · have hn : (D'.padAfter U''.path.length).n = D'.n := rfl
      refine smaller q₁ hq (D'.padAfter U''.path.length) (by rw [hn]; omega) e δ''
        ⟨askD, hq₀, ord, notUnit, ?_⟩
      intro δ₃ h nz'
      rw [← Mode.coarse.inj h]
      exact liveD nz'
  exact compose given X W' U'' D' i r δ C' receipt VV' q' M' ok' profile' ρ' high run Cst shapeC closedV' saved'
    invariant' bounds' positiveV' decay' visH' roomV' quietV' startV' alignedV selU frontU laterU stillU
    (fun _ => visX)
    (fun cuts => D'.cutsKeepSlices_padAfter U''.path.length (copySlices (liftSlices cuts).1 (liftSlices cuts).2)) inner

#print axioms visible_of_pow_lower
#print axioms Visible.of_le_two_mul
#print axioms floorChoice.coarse_lower
#print axioms Endpoint.countP_adjust_path
#print axioms boundedCoarse_of_composition

end Hilbert16.CleanRoom.InductionCases
