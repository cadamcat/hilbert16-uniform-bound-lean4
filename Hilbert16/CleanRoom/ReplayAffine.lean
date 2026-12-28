import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineNear
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReplayNarrow
import Hilbert16.CleanRoom.ReplayOpening
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # A center affine change in the replay

An affine change of the center inputs is replayed by the lifted affine
change that commutes with the selection of the common inputs. Both charts
read their old slots through their affine input maps, the lifted frozen
balls are carried into the old ones, and the slot comparisons of the
replay hold after both changes, at one order less.
Source: `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

/-- The slot comparisons of the replay pass through an affine change of
the center inputs and the lifted affine change commuting with the
selection. -/
theorem slotsIn_affine {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
    {cU cU' : Space NU} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {YU' : Fin (dU + 1) → RealPacketField TU GU NU cU'} {BU' : PacketRegimeWitness (YU' 0).core}
    (HU' : StageHistory source YU' BU')
    (closureU' : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU' BU' g → HU'.Formed g)
    (L : Space NU ≃L[ℝ] Space NU)
    (domU : ∀ x, x ∈ (YU' 0).core.realDomain ↔
      affinePacketInput KU cU cU' L x ∈ (YU 0).core.realDomain)
    (valU : ∀ i, ∀ x ∈ (YU' 0).core.realDomain,
      (YU' i).value x = (YU i).value (affinePacketInput KU cU cU' L x))
    (scaleU : ∀ x ∈ (YU' 0).core.realDomain,
      (YU' 0).scale x = (YU 0).scale (affinePacketInput KU cU cU' L x))
    (anchU : ∀ a, affinePacketInput KU cU cU' L (BU'.point a) = BU.point a)
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    (HW : StageHistory source YW BW) (changesW : HW.OrdinaryChanges) (cW' : Space NW)
    (L' : Space NW ≃L[ℝ] Space NW)
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    (hcomm : ∀ x, select σ τF (affinePacketInput KW cW cW' L' x) =
      affinePacketInput KU cU cU' L (select σ τF x))
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates MU (γs t))
    (h : SlotsIn YU BU YW BW σ τF freeW ρ s power (budget + 1) γs) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW NW cW')
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (S : Segment HW.endpoint HW.endpoint HW'.endpoint),
      S.retention = Retention.identity HW.endpoint ∧ S.Plain ∧
      S.changes = [.affine cW cW' L'] ∧
      HW.endpoint.indexAt HW'.endpoint S.earlier = id ∧
      SlotsIn YU' BU' YW' BW' σ τF freeW ρ s power budget γs := by
  obtain ⟨YW', BW', HW', S, hret, hplain, hch, idx, inp, kept, valW, roomT, nearT⟩ :=
    HW.affine_near changesW cW' L'
  obtain ⟨τB, τM, hs, anchor, roomW, roomWU, leavesB, leavesM⟩ := h
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have nonneg' : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  -- the lifted anchors are kept by the lifted input map
  have keptW : ∀ᶠ a in atTop, affinePacketInput KW cW cW' L' (BW'.point a) = BW.point a := by
    filter_upwards [kept] with a ha
    have e := ha
    rw [inp, idx] at e
    exact e
  -- the lifted frozen balls go into the old ones
  have into : ∀ᶠ i in atTop, ∀ x ∈ frozenSlice freeW BW'.point i,
      affinePacketInput KW cW cW' L' x ∈ frozenSlice freeW BW.point i := by
    filter_upwards [Endpoint.frozen_into_of S.earlier kept freeW freeW (fun _ => rfl)] with i hi x hx
    have e := hi x hx
    rw [inp, idx] at e
    exact e
  have maps : MapsRegions BW'.point ρ power (frozenSlice freeW BW'.point) BW.point power
      (frozenSlice freeW BW.point) (fun _ => affinePacketInput KW cW cW' L') :=
    MapsRegions.of_growDIn (order := 1) le_rfl (fun l => GrowDIn.affine_coord _ _ _ l)
      (frozenSlice_convex _ _) (keptW.mono fun i hi => ⟨frozenSlice_anchor _ _ i, hi⟩) into le_rfl
      unit
  -- the center input map is injective
  have back : ∀ x, affinePacketInput KU cU' cU L.symm (affinePacketInput KU cU cU' L x) = x := by
    intro x
    have e := affinePacketInput_inverse (k := KU) cU' cU L.symm x
    simpa using e
  have anchor' : ∀ᶠ a in atTop, select σ τF (BW'.point a) = BU'.point (s a) := by
    filter_upwards [keptW, anchor] with a h1 h2
    have e : affinePacketInput KU cU cU' L (select σ τF (BW'.point a)) =
        affinePacketInput KU cU cU' L (BU'.point (s a)) := by
      rw [← hcomm, h1, h2, anchU]
    have e' := congrArg (affinePacketInput KU cU' cU L.symm) e
    rwa [back, back] at e'
  have roomW' := roomT freeW ρ power unit' roomW
  have roomWU' : RoomIn BW'.point ρ power (frozenSlice freeW BW'.point)
      (select σ τF ⁻¹' (YU' 0).core.realDomain) := by
    obtain ⟨c, hc, ev⟩ := roomWU
    obtain ⟨c', hc', ev'⟩ := maps c hc
    refine ⟨c', hc', ?_⟩
    filter_upwards [ev, ev'] with i hi hi' x hx
    have e := hi (hi' x hx)
    show select σ τF x ∈ (YU' 0).core.realDomain
    rw [domU, ← hcomm]
    exact e
  have openU := (YU' 0).core.realDomain_open
  have openW := (YW' 0).core.realDomain_open
  -- reading a lifted slot through the lifted input map is the new slot on the new room
  have firstW : ∀ (j : Fin (dW + 1)) {o A : ℕ} {g : ℕ → Space (NW + KW) → ℝ},
      NearIn BW'.point ρ power (frozenSlice freeW BW'.point) o A
        (fun _ x => (YW j).value (affinePacketInput KW cW cW' L' x)) g →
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
  refine ⟨YW', BW', HW', S, hret, hplain, hch, idx, τB, τM, hs, anchor', roomW', roomWU',
    fun o A hle l => ⟨?_, ?_⟩, fun o A hle t => ⟨?_, ?_⟩⟩
  · obtain ⟨nB, -⟩ := leavesB (o + 1) A (by omega) l
    have pulled := nearT freeW ρ power (o + 1) A (YW (τB l)).value ((YU l).value ∘ select σ τF)
      (by omega) unit nB
    have e : (fun (_ : ℕ) x => ((YU l).value ∘ select σ τF) (affinePacketInput KW cW cW' L' x)) =
        fun _ => ((YU l).value ∘ affinePacketInput KU cU cU' L) ∘ select σ τF := by
      funext i x
      simp only [Function.comp_apply, hcomm]
    rw [e] at pulled
    have eq : EqOn ((YU l).value ∘ affinePacketInput KU cU cU' L) (YU' l).value
        (YU' 0).core.realDomain := fun y hy => (valU l y hy).symm
    exact (firstW (τB l) (NearIn.select_congr openU eq pulled roomWU' nonneg')).of_le
      (Nat.le_succ o) le_rfl unit
  · exact HU'.growIn_select_formed closureU' (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ hτ freeU freeW hfree hs anchor'
      lim unit roomWU' o
  · obtain ⟨nM, -⟩ := leavesM (o + 1) A (by omega) t
    have pulled := nearT freeW ρ power (o + 1) A (YW (τM t)).value
      (monomialValue (YU 0) (γs t) ∘ select σ τF) (by omega) unit nM
    have e : (fun (_ : ℕ) x => (monomialValue (YU 0) (γs t) ∘ select σ τF)
        (affinePacketInput KW cW cW' L' x)) =
        fun _ => (monomialValue (YU 0) (γs t) ∘ affinePacketInput KU cU cU' L) ∘ select σ τF := by
      funext i x
      simp only [Function.comp_apply, hcomm]
    rw [e] at pulled
    have eq : EqOn (monomialValue (YU 0) (γs t) ∘ affinePacketInput KU cU cU' L)
        (monomialValue (YU' 0) (γs t)) (YU' 0).core.realDomain := by
      intro y hy
      simp only [Function.comp_apply, monomialValue, scaleU y hy]
    exact (firstW (τM t) (NearIn.select_congr openU eq pulled roomWU' nonneg')).of_le
      (Nat.le_succ o) le_rfl unit
  · exact HU'.growIn_select_formed closureU' (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (YU' 0) BU' (γs t) (nonneg t))
      hσ hτ freeU freeW hfree hs anchor' lim unit roomWU' o

#print axioms slotsIn_affine

end Hilbert16.CleanRoom
