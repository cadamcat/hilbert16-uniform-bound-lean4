import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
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
import Hilbert16.CleanRoom.FormulaBounded
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenFree
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LimitsAlong
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReplayNarrow
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The replay steps about points that track the center anchors

Narrowing, passing to a subsequence of the center anchors, an affine
change and a passive extension keep the slot comparisons of the replay
when the selected lifted anchors only track the center anchors. An affine
change carries the tracking points by its inverse; a passive extension
inserts lifted passive values converging to the passive point.
Source: `04-calculus.tex:95–109,1121–1133`, `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Tracking

variable {n k : ℕ}

/-- Tracking passes to a subsequence of the anchors along which the
tracked indices factor. -/
theorem Tracks.subsequence {A : ℕ → Space (n + k)} {b : Space n} {t : ℕ → Space (n + k)}
    {s : ℕ → ℕ} (h : Tracks A b t s) (sel : ℕ → ℕ) {s' : ℕ → ℕ}
    (hs' : Tendsto s' atTop atTop) (factor : ∀ᶠ a in atTop, s a = sel (s' a)) :
    Tracks (A ∘ sel) b t s' := by
  refine ⟨hs', h.2.1, ?_⟩
  intro ε hε
  filter_upwards [h.2.2 ε hε, factor] with a h1 h2 i
  simpa only [Function.comp_apply, h2] using h1 i

/-- Tracking passes through an affine change of the ordinary inputs that
carries the new anchors and points to the old ones. -/
theorem Tracks.affine {A A' : ℕ → Space (n + k)} {b b' : Space n} {t t' : ℕ → Space (n + k)}
    {s : ℕ → ℕ} (h : Tracks A b t s) (L : Space n ≃L[ℝ] Space n)
    (anch : ∀ a, affinePacketInput k b b' L (A' a) = A a)
    (pts : ∀ᶠ a in atTop, affinePacketInput k b b' L (t' a) = t a) :
    Tracks A' b' t' s := by
  have back : ∀ x, affinePacketInput k b' b L.symm (affinePacketInput k b b' L x) = x := by
    intro x
    have e := affinePacketInput_inverse (k := k) b' b L.symm x
    simpa using e
  refine ⟨h.1, ?_, ?_⟩
  · have cont : Continuous (affineOrdinaryMap b' b L.symm) :=
      continuous_const.add L.symm.continuous
    have e := (cont.tendsto b).comp h.2.1
    rw [affineOrdinaryMap_base] at e
    refine e.congr' ?_
    filter_upwards [pts] with a ha
    funext j
    have e1 := affinePacketInput_ordinary (k := k) b' b L.symm (t a) j
    rw [← ha, back] at e1
    simp only [Function.comp_apply]
    rw [← ha]
    exact e1.symm
  · intro ε hε
    filter_upwards [h.2.2 ε hε, pts] with a h1 h2 i
    have e := h1 i
    rw [← h2, ← anch (s a), affinePacketInput_free, affinePacketInput_free] at e
    exact e

/-- Tracking passes to a passive extension, with any passive values at the
anchors and passive values at the points converging to the passive
point. -/
theorem Tracks.passive {q : ℕ} {A : ℕ → Space (n + k)} {b : Space n} {t : ℕ → Space (n + k)}
    {s : ℕ → ℕ} (h : Tracks A b t s) {r : Space q} (uA uT : ℕ → Space q)
    (huT : Tendsto uT atTop (𝓝 r)) :
    Tracks (fun a => passiveInputInsert n q k (A a) (uA a)) (Fin.append b r)
      (fun a => passiveInputInsert n q k (t a) (uT a)) s := by
  refine ⟨h.1, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [passiveInputInsert] using (tendsto_pi_nhds.1 h.2.1) i
    · simpa [passiveInputInsert] using (tendsto_pi_nhds.1 huT) i
  · intro ε hε
    filter_upwards [h.2.2 ε hε] with a ha i
    simpa [passiveInputInsert] using ha i

end Tracking

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A₀ : PacketRegimeWitness P.core}
  {source : RootCertificate P A₀}

namespace StageHistory

variable {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU} {cU : Space NU}
  {YU : Fin (dU + 1) → RealPacketField TU GU NU cU} {BU : PacketRegimeWitness (YU 0).core}

/-- A well-formed center formula with bounded monomials, read through the
selection, grows with no loss on the frozen balls about later anchors
that select points tracking the center anchors and are selected into the
center room. -/
theorem growIn_select_formed_tracking (HU : StageHistory source YU BU)
    (closureU : ∀ g : PacketFormula (dU + 1) NU MU KU, Stage.wellFormed YU BU g → HU.Formed g)
    (f : PacketFormula (dU + 1) NU MU KU) (wf : Stage.wellFormed YU BU f)
    (bounded : ∀ γ ∈ f.Monomials, PacketFormula.BoundedNear BU.point cU
      (fun x => Real.exp (-(∑ i, γ i * (YU 0).scale x i))))
    {NW KW : ℕ} {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {a : ℕ → Space (NW + KW)} {s : ℕ → ℕ}
    (track : Tracks BU.point cU (fun i => select σ τF (a i)) s)
    {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' (YU 0).core.realDomain))
    (order : ℕ) :
    GrowIn a ρ power (frozenSlice freeW a) order 0 (fun _ => HU.value f ∘ select σ τF) := by
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  obtain ⟨ok, result, -⟩ := closureU f wf
  have pos := (HU.formula_bounded f wf ok bounded).2
  have roomU := RoomIn.of_select hσ hτ freeU freeW hfree (a' := fun i => select σ τF (a i))
    (Eventually.of_forall fun _ => rfl) room
  have roomP := RoomIn.of_restriction_tracking result.1 BU track roomU unit'
  exact HU.growIn_select_tracking f ok pos freeU freeW hfree track lim order roomP unit

end StageHistory

/-- The slot comparisons of the replay pass to a narrowing of the center
room into which the lifted balls are selected. -/
theorem SlotsTrack.narrow {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
    {cU : Space NU} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ s power budget γs)
    (U : Set (Space NU)) (W : Set (Space KU)) (hc : Stage.cuttable YU U W)
    (points : ∀ a, BU.point a ∈ productSet U W)
    (room : RoomIn BW.point ρ power (frozenSlice freeW BW.point)
      (select σ τF ⁻¹' (Stage.cut YU U W hc 0).core.realDomain))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    SlotsTrack (Stage.cut YU U W hc) (Stage.cutAnchors YU BU U W hc points) YW BW σ τF freeW ρ s
      power budget γs := by
  obtain ⟨τB, τM, track, roomW, -, leavesB, leavesM⟩ := h
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have restr := recutField_restriction (U := U) (W := W) (YU 0) (hc.choose 0) (hc.choose_spec.complex 0)
  have openC := (Stage.cut YU U W hc 0).core.realDomain_open
  refine ⟨τB, τM, track, roomW, room, leavesB, fun o A hle t => ?_⟩
  obtain ⟨nM, gM⟩ := leavesM o A hle t
  have eqM : EqOn (monomialValue (YU 0) (γs t)) (monomialValue (Stage.cut YU U W hc 0) (γs t))
      (Stage.cut YU U W hc 0).core.realDomain := by
    intro y hy
    have e : (Stage.cut YU U W hc 0).scale y = (YU 0).scale y := restr.scale y hy
    simp only [monomialValue, e]
  exact ⟨NearIn.select_congr openC eqM nM room nonneg,
    GrowIn.select_congr openC eqM gM room nonneg⟩

/-- The slot comparisons of the replay pass to a subsequence of the center
anchors along which the tracked indices factor. -/
theorem SlotsTrack.subsequence {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
    {cU : Space NU} {YU : Fin (dU + 1) → RealPacketField TU GU NU cU}
    {BU : PacketRegimeWitness (YU 0).core}
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW} {k₁ : ℕ} {freeW : Fin k₁ → Fin KW}
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget r : ℕ} {γs : Fin r → Space MU}
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ s power budget γs)
    (sel : ℕ → ℕ) (strict : StrictMono sel) {s' : ℕ → ℕ} (hs' : Tendsto s' atTop atTop)
    (factor : ∀ᶠ a in atTop, s a = sel (s' a)) :
    SlotsTrack YU (reindex BU sel strict) YW BW σ τF freeW ρ s' power budget γs := by
  obtain ⟨τB, τM, track, roomW, roomWU, leavesB, leavesM⟩ := h
  exact ⟨τB, τM, track.subsequence sel hs' factor, roomW, roomWU, leavesB, leavesM⟩

/-- The slot comparisons of the replay pass through an affine change of
the center inputs and the lifted affine change commuting with the
selection. -/
theorem slotsTrack_affine {TU : Type} {MU NU KU dU : ℕ} {GU : FlagSignature MU KU}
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
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ s power (budget + 1) γs) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW NW cW')
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (S : Segment HW.endpoint HW.endpoint HW'.endpoint),
      S.retention = Retention.identity HW.endpoint ∧ S.Plain ∧
      S.changes = [.affine cW cW' L'] ∧
      HW.endpoint.indexAt HW'.endpoint S.earlier = id ∧
      HW.endpoint.inputAt HW'.endpoint S.earlier = affinePacketInput KW cW cW' L' ∧
      HW.endpoint.AnchorsKept HW'.endpoint S.earlier ∧
      SlotsTrack YU' BU' YW' BW' σ τF freeW ρ s power budget γs := by
  obtain ⟨YW', BW', HW', S, hret, hplain, hch, idx, inp, kept, valW, roomT, nearT⟩ :=
    HW.affine_near changesW cW' L'
  obtain ⟨τB, τM, track, roomW, roomWU, leavesB, leavesM⟩ := h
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
  -- the selected lifted anchors track the new center anchors
  have pts : ∀ᶠ a in atTop, affinePacketInput KU cU cU' L (select σ τF (BW'.point a)) =
      select σ τF (BW.point a) := by
    filter_upwards [keptW] with a h1
    rw [← hcomm, h1]
  have track' : Tracks BU'.point cU' (fun i => select σ τF (BW'.point i)) s :=
    track.affine L anchU pts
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
  refine ⟨YW', BW', HW', S, hret, hplain, hch, idx, inp, kept, τB, τM, track', roomW', roomWU',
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
  · exact HU'.growIn_select_formed_tracking closureU' (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ hτ freeU freeW hfree track'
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
  · exact HU'.growIn_select_formed_tracking closureU' (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (YU' 0) BU' (γs t) (nonneg t))
      hσ hτ freeU freeW hfree track' lim unit roomWU' o

/-- The slot comparisons of the replay pass through a passive extension of
the center chart and the lifted passive extension at the same point, along
the passive values at the selected center anchors. -/
theorem slotsTrack_passive {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU}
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
    (uU : ℕ → Space q)
    (anchU : ∀ a, BU'.point a = passiveInputInsert NU q KU (BU.point a) (uU a))
    {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {cW : Space NW}
    {YW : Fin (dW + 1) → RealPacketField TW GW NW cW} {BW : PacketRegimeWitness (YW 0).core}
    (HW : StageHistory source YW BW) (changesW : HW.OrdinaryChanges)
    (uW : ℕ → Space q) (huW : Tendsto uW atTop (𝓝 r))
    {σ : Fin NU → Fin NW} {τF : Fin KU → Fin KW}
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    {k₁ : ℕ} (freeU : Fin k₁ → Fin KU) (freeW : Fin k₁ → Fin KW)
    (hfree : ∀ j, τF (freeU j) = freeW j)
    {ρ : ℕ → ℝ} {s : ℕ → ℕ} {power budget rr : ℕ} {γs : Fin rr → Space MU}
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates MU (γs t))
    (h : SlotsTrack YU BU YW BW σ τF freeW ρ s power (budget + 1) γs) :
    ∃ (YW' : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append cW r))
      (BW' : PacketRegimeWitness (YW' 0).core) (HW' : StageHistory source YW' BW')
      (hW : HW.endpoint.Earlier HW'.endpoint),
      HW'.endpoint.instructions = HW.endpoint.instructions ++ [.passive r] ∧
      HW.endpoint.indexAt HW'.endpoint hW = id ∧
      HW.endpoint.inputAt HW'.endpoint hW =
        (passiveInputProjection NW q KW : Space ((NW + q) + KW) → Space (NW + KW)) ∧
      (∀ a, BW'.point a = passiveInputInsert NW q KW (BW.point a) (uW a)) ∧
      SlotsTrack YU' BU' YW' BW' (passiveSigma σ q) τF freeW ρ s power budget γs := by
  obtain ⟨τB, τM, track, roomW, roomWU, leavesB, leavesM⟩ := h
  obtain ⟨YW', BW', HW', hW, hins, idx, inp, anchW, valW, roomT, mapsT, nearT⟩ :=
    HW.passive_near changesW r uW huW
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have nonneg' : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have maps := mapsT freeW ρ power unit
  have track' : Tracks BU'.point (Fin.append cU r)
      (fun i => select (passiveSigma σ q) τF (BW'.point i)) s := by
    have e : (fun i => select (passiveSigma σ q) τF (BW'.point i)) =
        fun i => passiveInputInsert NU q KU (select σ τF (BW.point i)) (uW i) := by
      funext i
      rw [anchW i, select_passiveInsert]
    have e' : BU'.point = fun a => passiveInputInsert NU q KU (BU.point a) (uU a) := funext anchU
    rw [e, e']
    exact track.passive uU uW huW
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
  refine ⟨YW', BW', HW', hW, hins, idx, inp, anchW, τB, τM, track', roomW', roomWU',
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
  · exact HU'.growIn_select_formed_tracking closureU' (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ' hτ freeU freeW hfree track'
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
  · exact HU'.growIn_select_formed_tracking closureU' (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (YU' 0) BU' (γs t) (nonneg t))
      hσ' hτ freeU freeW hfree track' lim unit roomWU' o

#print axioms Tracks.subsequence
#print axioms Tracks.affine
#print axioms Tracks.passive
#print axioms StageHistory.growIn_select_formed_tracking
#print axioms SlotsTrack.narrow
#print axioms SlotsTrack.subsequence
#print axioms slotsTrack_affine
#print axioms slotsTrack_passive

end Hilbert16.CleanRoom
