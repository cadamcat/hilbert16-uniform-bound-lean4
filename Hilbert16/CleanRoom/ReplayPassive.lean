import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryPullback
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayAffine
import Hilbert16.CleanRoom.ReplayOpening
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.Retest.PrefixSupport
/-! # A center passive extension in the replay

A passive extension of the center chart is replayed by appending the same
passive point to the lifted chart, along the passive values read at the
selected center anchors. The selection extends by the identity on the new
coordinates and commutes with both passive input maps. Both charts read
their old slots through the projection, the lifted frozen balls are carried
into the old ones, and the slot comparisons of the replay hold after both
extensions, at one order less.
Source: `04-calculus.tex:95–109,1121–1133`, `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section passiveSelect

variable {n n' k k' q : ℕ}

/-- An ordinary embedding extended by the identity on appended passive
coordinates. -/
def passiveSigma (σ : Fin n → Fin n') (q : ℕ) : Fin (n + q) → Fin (n' + q) :=
  Fin.addCases (fun i => Fin.castAdd q (σ i)) (fun j => Fin.natAdd n' j)

theorem passiveSigma_injective {σ : Fin n → Fin n'} (hσ : Function.Injective σ) (q : ℕ) :
    Function.Injective (passiveSigma σ q) := by
  intro i i'
  induction i using Fin.addCases with
  | left j =>
    induction i' using Fin.addCases with
    | left j' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left] at e
      exact congrArg _ (hσ (Fin.castAdd_injective _ _ e))
    | right l' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right] at e
      have v := congrArg Fin.val e
      have := (σ j).isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
  | right l =>
    induction i' using Fin.addCases with
    | left j' =>
      intro e
      simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right] at e
      have v := congrArg Fin.val e
      have := (σ j').isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at v
      omega
    | right l' =>
      intro e
      simp only [passiveSigma, Fin.addCases_right] at e
      exact congrArg _ (Fin.natAdd_injective _ _ e)

/-- The selection commutes with the passive projections. -/
theorem select_passiveProjection (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (x : Space ((n' + q) + k')) :
    select σ τ (passiveInputProjection n' q k' x) =
      passiveInputProjection n q k (select (passiveSigma σ q) τ x) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp [passiveInputProjection, passiveInputIndex, passiveSigma]
  | right l =>
    simp [passiveInputProjection, passiveInputIndex]

/-- The extended selection reads inserted passive values unchanged. -/
theorem select_passiveInsert (σ : Fin n → Fin n') (τ : Fin k → Fin k') (x : Space (n' + k'))
    (v : Space q) :
    select (passiveSigma σ q) τ (passiveInputInsert n' q k' x v) =
      passiveInputInsert n q k (select σ τ x) v := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left i => simp [passiveInputInsert, passiveSigma]
    | right i => simp [passiveInputInsert, passiveSigma]
  | right l => simp [passiveInputInsert]

end passiveSelect

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

namespace StageHistory

variable {Tag : Type} {M K D N : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (D + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A passive extension carries the rooms, the frozen balls and the
comparisons about the anchors to the extended chart, read through the
passive projection. -/
theorem passive_near (changes : H.OrdinaryChanges) {q : ℕ} (r : Space q) (u : ℕ → Space q)
    (hu : Tendsto u atTop (𝓝 r)) :
    ∃ (Y' : Fin (D + 1) → RealPacketField Tag G (N + q) (Fin.append c r))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (h : H.endpoint.Earlier H'.endpoint),
      H'.endpoint.instructions = H.endpoint.instructions ++ [.passive r] ∧
      H.endpoint.indexAt H'.endpoint h = id ∧
      H.endpoint.inputAt H'.endpoint h =
        (passiveInputProjection N q K : Space ((N + q) + K) → Space (N + K)) ∧
      (∀ a, B'.point a = passiveInputInsert N q K (B.point a) (u a)) ∧
      (∀ i, ∀ x ∈ (Y' i).core.realDomain,
        passiveInputProjection N q K x ∈ (Y i).core.realDomain ∧
        (Y' i).value x = (Y i).value (passiveInputProjection N q K x)) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point ρ pw (frozenSlice free B'.point) (Y' 0).core.realDomain) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
        MapsRegions B'.point ρ pw (frozenSlice free B'.point) B.point pw (frozenSlice free B.point)
          (fun _ => passiveInputProjection N q K)) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw order accuracy : ℕ)
        (f g : Space (N + K) → ℝ), 1 ≤ order →
        (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
        NearIn B.point ρ pw (frozenSlice free B.point) order accuracy (fun _ => f) (fun _ => g) →
        NearIn B'.point ρ pw (frozenSlice free B'.point) order accuracy
          (fun _ x => f (passiveInputProjection N q K x))
          (fun _ x => g (passiveInputProjection N q K x)) := by
  obtain ⟨ok, points⟩ := H.passive_step changes r u hu
  let Mv := Move.passive c r u hu
  have h := H.move_earlier Mv ok points
  have idx := H.move_indexAt Mv ok points h
  have inp : H.endpoint.inputAt (H.move Mv ok points).endpoint h =
      (passiveInputProjection N q K : Space ((N + q) + K) → Space (N + K)) :=
    H.move_inputAt Mv ok points h
  have inv : ∀ a, Mv.input K (Mv.sample K B.point a) = B.point a :=
    Move.input_sample_passive _ _ _ _ B.point
  have kept := H.move_anchorsKept Mv ok points inv h
  have anchors : ∀ a, (H.move Mv ok points).endpoint.anchors.point a = Mv.sample K B.point a :=
    fun a => congrFun (H.move_anchors Mv ok points) a
  have grow : ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw order : ℕ) (l : Fin (N + K)),
      GrowDIn (H.move Mv ok points).endpoint.anchors.point ρ pw
        (frozenSlice free (H.move Mv ok points).endpoint.anchors.point) order 0
        (fun _ x => passiveInputProjection N q K x l) := fun free ρ pw order l =>
    GrowDIn.of_clm ((ContinuousLinearMap.proj l).comp (passiveInputProjection N q K))
  refine ⟨_, _, H.move Mv ok points, h, H.move_instructions Mv ok points, idx, inp, anchors,
    fun i x hx => Move.actual (M := Mv) (Y := Y) ok i hx, ?_, ?_, ?_⟩
  · intro k' free ρ pw unit room
    have into := Endpoint.frozen_into_of h kept free free (fun _ => rfl)
    refine H.roomIn_move Mv ok points inv room (into.mono fun i hi y hy => ?_) unit
    have e := hi y hy
    rw [inp, idx] at e
    exact e
  · intro k' free ρ pw unit
    have into : ∀ᶠ i in atTop, ∀ x ∈ frozenSlice free (H.move Mv ok points).endpoint.anchors.point i,
        passiveInputProjection N q K x ∈ frozenSlice free B.point i := by
      filter_upwards [Endpoint.frozen_into_of h kept free free (fun _ => rfl)] with i hi x hx
      have e := hi x hx
      rw [inp, idx] at e
      exact e
    refine MapsRegions.of_growDIn (order := 1) le_rfl (fun l => grow free ρ pw 1 l)
      (frozenSlice_convex _ _) (Eventually.of_forall fun i => ⟨frozenSlice_anchor _ _ i, ?_⟩)
      into le_rfl unit
    have e := inv i
    rw [← anchors i] at e
    exact e
  · intro k' free ρ pw order accuracy f g one unit near
    have grow' : ∀ l, GrowDIn (H.move Mv ok points).endpoint.anchors.point
        (ρ ∘ H.endpoint.indexAt (H.move Mv ok points).endpoint h) pw
        (frozenSlice free (H.move Mv ok points).endpoint.anchors.point) order 0
        (fun _ x => H.endpoint.inputAt (H.move Mv ok points).endpoint h x l) := by
      intro l
      rw [inp]
      exact grow free _ pw order l
    have pulled := NearIn.pullback h kept near grow' one (frozenSlice_convex _ _)
      (Eventually.of_forall fun i => frozenSlice_anchor _ _ i)
      (Endpoint.frozen_into_of h kept free free (fun _ => rfl)) le_rfl unit
    rw [idx, inp] at pulled
    exact pulled

end StageHistory

/-- The slot comparisons of the replay pass through a passive extension of
the center chart and the lifted passive extension at the same point, along
the passive values at the selected center anchors. -/
theorem slotsIn_passive {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU}
    {cU : Space NU} {r : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {YU' : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append cU r)}
    {BU' : PacketRegimeWitness (YU' 0).core}
    (HU' : StageHistory source YU' BU')
    (closureU' : ∀ g : PacketFormula (dU + 1) (NU + q) MU KU,
      Stage.wellFormed YU' BU' g → HU'.Formed g)
    (domU : ∀ x, x ∈ (YU' 0).core.realDomain ↔
      passiveInputProjection NU q KU x ∈ (YU 0).core.realDomain)
    (valU : ∀ i, ∀ x ∈ (YU' 0).core.realDomain,
      (YU' i).value x = (YU i).value (passiveInputProjection NU q KU x))
    (scaleU : ∀ x ∈ (YU' 0).core.realDomain,
      (YU' 0).scale x = (YU 0).scale (passiveInputProjection NU q KU x))
    (uU : ℕ → Space q) (huU : Tendsto uU atTop (𝓝 r))
    (anchU : ∀ a, BU'.point a = passiveInputInsert NU q KU (BU.point a) (uU a))
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    (HW : StageHistory source YW BW) (changesW : HW.OrdinaryChanges)
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget rr : ℕ} {γs : Fin rr → Space MU}
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates MU (γs t))
    (h : SlotsIn YU BU YW BW σ τF freeW ρ s power (budget + 1) γs) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append cW r))
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (hW : HW.endpoint.Earlier HW'.endpoint),
      HW'.endpoint.instructions = HW.endpoint.instructions ++ [.passive r] ∧
      HW.endpoint.indexAt HW'.endpoint hW = id ∧
      HW.endpoint.inputAt HW'.endpoint hW =
        (passiveInputProjection NW q KW : Space ((NW + q) + KW) → Space (NW + KW)) ∧
      SlotsIn YU' BU' YW' BW' (passiveSigma σ q) τF freeW ρ s power budget γs := by
  obtain ⟨τB, τM, hs, anchor, roomW, roomWU, leavesB, leavesM⟩ := h
  obtain ⟨YW', BW', HW', hW, hins, idx, inp, anchW, valW, roomT, mapsT, nearT⟩ :=
    HW.passive_near changesW r (uU ∘ s) (huU.comp hs)
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have nonneg' : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have maps := mapsT freeW ρ power unit
  have anchor' : ∀ᶠ a in atTop,
      select (passiveSigma σ q) τF (BW'.point a) = BU'.point (s a) := by
    filter_upwards [anchor] with a ha
    have e1 := anchW a
    simp only [Function.comp_apply] at e1
    rw [e1, anchU (s a), select_passiveInsert, ha]
  have roomW' := roomT freeW ρ power unit' roomW
  have roomWU' : RoomIn BW'.point ρ power (frozenSlice freeW BW'.point)
      (select (passiveSigma σ q) τF ⁻¹' (YU' 0).core.realDomain) := by
    obtain ⟨c, hc, ev⟩ := roomWU
    obtain ⟨c', hc', ev'⟩ := maps c hc
    refine ⟨c', hc', ?_⟩
    filter_upwards [ev, ev'] with i hi hi' x hx
    have e := hi (hi' x hx)
    show select (passiveSigma σ q) τF x ∈ (YU' 0).core.realDomain
    rw [domU, ← select_passiveProjection]
    exact e
  have openU := (YU' 0).core.realDomain_open
  have openW := (YW' 0).core.realDomain_open
  have hσ' := passiveSigma_injective hσ q
  -- reading a lifted slot through the projection is the new slot on the new room
  have firstW : ∀ (j : Fin (dW + 1)) {o A : ℕ} {g : ℕ → Space ((NW + q) + KW) → ℝ},
      NearIn BW'.point ρ power (frozenSlice freeW BW'.point) o A
        (fun _ x => (YW j).value (passiveInputProjection NW q KW x)) g →
      NearIn BW'.point ρ power (frozenSlice freeW BW'.point) o A (fun _ => (YW' j).value) g := by
    intro j o A g near
    obtain ⟨c, hc, ev⟩ := roomW'
    refine NearIn.congr near ⟨c, hc, ?_⟩ nonneg'
    filter_upwards [ev] with i hi x hx
    refine ⟨?_, Filter.EventuallyEq.rfl⟩
    filter_upwards [openW.mem_nhds (hi hx)] with y hy
    have hy' : y ∈ (YW' j).core.realDomain := by
      rw [HW'.ready.2.2.2 j]
      exact hy
    exact ((valW j y hy').2).symm
  refine ⟨YW', BW', HW', hW, hins, idx, inp, τB, τM, hs, anchor', roomW', roomWU',
    fun o A hle l => ⟨?_, ?_⟩, fun o A hle t => ⟨?_, ?_⟩⟩
  · obtain ⟨nB, -⟩ := leavesB (o + 1) A (by omega) l
    have pulled := nearT freeW ρ power (o + 1) A (YW (τB l)).value ((YU l).value ∘ select σ τF)
      (by omega) unit nB
    have e : (fun (_ : ℕ) x => ((YU l).value ∘ select σ τF) (passiveInputProjection NW q KW x)) =
        fun _ => ((YU l).value ∘ passiveInputProjection NU q KU) ∘
          select (passiveSigma σ q) τF := by
      funext i x
      simp only [Function.comp_apply, select_passiveProjection]
    rw [e] at pulled
    have eq : EqOn ((YU l).value ∘ passiveInputProjection NU q KU) (YU' l).value
        (YU' 0).core.realDomain := fun y hy => (valU l y hy).symm
    exact (firstW (τB l) (NearIn.select_congr openU eq pulled roomWU' nonneg')).of_le
      (Nat.le_succ o) le_rfl unit
  · exact HU'.growIn_select_formed closureU' (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ' hτ freeU freeW hfree hs anchor'
      lim unit roomWU' o
  · obtain ⟨nM, -⟩ := leavesM (o + 1) A (by omega) t
    have pulled := nearT freeW ρ power (o + 1) A (YW (τM t)).value
      (monomialValue (YU 0) (γs t) ∘ select σ τF) (by omega) unit nM
    have e : (fun (_ : ℕ) x => (monomialValue (YU 0) (γs t) ∘ select σ τF)
        (passiveInputProjection NW q KW x)) =
        fun _ => (monomialValue (YU 0) (γs t) ∘ passiveInputProjection NU q KU) ∘
          select (passiveSigma σ q) τF := by
      funext i x
      simp only [Function.comp_apply, select_passiveProjection]
    rw [e] at pulled
    have eq : EqOn (monomialValue (YU 0) (γs t) ∘ passiveInputProjection NU q KU)
        (monomialValue (YU' 0) (γs t)) (YU' 0).core.realDomain := by
      intro y hy
      simp only [Function.comp_apply, monomialValue, scaleU y hy]
    exact (firstW (τM t) (NearIn.select_congr openU eq pulled roomWU' nonneg')).of_le
      (Nat.le_succ o) le_rfl unit
  · exact HU'.growIn_select_formed closureU' (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (YU' 0) BU' (γs t) (nonneg t))
      hσ' hτ freeU freeW hfree hs anchor' lim unit roomWU' o

#print axioms passiveSigma_injective
#print axioms select_passiveProjection
#print axioms select_passiveInsert
#print axioms StageHistory.passive_near
#print axioms slotsIn_passive

end Hilbert16.CleanRoom
