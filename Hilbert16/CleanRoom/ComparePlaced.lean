import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompareAdmit
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreezeClose
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.MonomialBounded
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.ReplayTrackSteps
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # Comparisons at the opening pair of charts

At the first pair the projected inputs agree as maps, so every requested
derivative is compared. The selected anchors are images of the final
center hit. Thus they track the starting center anchors and the calculated
slot comparisons supply the initial data for chronological replay.
Source: `05-elimination.tex:233–245,254–281,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- The opening comparison holds also when this pair is read as a
prefix of a later segment with the same retained free coordinates. -/
theorem LiftRequest.inputsAtAnchor_opening (R : LiftRequest X I L) (V : Segment X I E)
    (start : I.Earlier W) (p : CommonInputs J W 1) (proj : CommonInputs J I 1)
    (thick : R.mode.fresh = 1) (hp : p.retains) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : ∀ x, proj.project (I.inputAt W start x) = p.project x)
    {ρ : ℕ → ℝ} {pw : ℕ} (nonneg : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ I.indexAt W start) i)
    (hk : I.k = W.k)
    (rooms : let slice := frozenSlice (fun j => Fin.cast hk (V.retention.free j)) W.anchors.point
      RoomIn W.anchors.point (ρ ∘ I.indexAt W start) pw slice W.field.core.realDomain ∧
        RoomIn W.anchors.point (ρ ∘ I.indexAt W start) pw slice (p.project ⁻¹' J.field.core.realDomain))
    (order accuracy : ℕ) : R.inputsAtAnchor V J W ρ pw order accuracy := by
  let q : CommonInputs J W R.mode.fresh :=
    ⟨p.ordinary, by rw [thick]; exact p.count, p.base, p.free⟩
  have retains : q.retains := by
    intro i
    exact (hp i).trans (congrArg (· + i.val) thick.symm)
  have hw (j : Fin X.k) : (V.retention.free j).val < W.k := (Fin.cast hk (V.retention.free j)).isLt
  have h : J.Earlier J := Or.inl rfl
  refine R.inputsAtAnchor_of_near V h start q proj retains lower hw ?_ rooms.1 rooms.2 nonneg
  intro l
  have same : (fun _ : ℕ => fun x => proj.project (I.inputAt W start x) l) =
      fun _ x => J.inputAt J h (q.project x) l := by
    funext i x
    rw [inputs, Endpoint.inputAt_refl h]
    rfl
  rw [same, Endpoint.inputAt_refl h]
  refine NearIn.refl (fun i x => ?_) nonneg
  change ContDiffAt ℝ order (fun x => q.project x l) x
  simp only [CommonInputs.project_eq_select]
  exact ((ContinuousLinearMap.proj l : Space (J.n + J.k) →L[ℝ] ℝ).comp
    (select q.ordinary (Fin.cast q.free.symm))).contDiff.contDiffAt

theorem CommonInputs.tracks_of_placement {l : ℕ} (p : CommonInputs J W l)
    (h : J.Earlier D) {time : ℕ → ℕ} (ht : Tendsto time atTop atTop)
    (aligned : ∀ i, p.project (W.anchors.point i) = J.inputAt D h (D.anchors.point (time i))) :
    Tracks J.anchors.point J.b (fun i => select p.ordinary (Fin.cast p.free.symm) (W.anchors.point i))
      (J.indexAt D h ∘ time) := by
  have tr := h.tracks_anchors
  simp only [← CommonInputs.project_eq_select p, aligned]
  exact ⟨tr.1.comp ht, tr.2.1.comp ht, fun ε hε => ht.eventually (tr.2.2 ε hε)⟩

theorem slotsTrack_of_placement {extra : ℕ} (p : CommonInputs J W extra)
    (closureJ : ∀ g : PacketFormula (J.d + 1) J.n J.m J.k,
      Stage.wellFormed J.slots J.anchors g → J.history.Formed g)
    (h : J.Earlier D) {time : ℕ → ℕ} (ht : Tendsto time atTop atTop)
    (aligned : ∀ i, p.project (W.anchors.point i) = J.inputAt D h (D.anchors.point (time i)))
    {ρ : ℕ → ℝ} {power : ℕ} (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    {k₁ : ℕ} (freeJ : Fin k₁ → Fin J.k) (freeW : Fin k₁ → Fin W.k)
    (hfree : ∀ j, Fin.cast p.free.symm (freeJ j) = freeW j)
    (roomW : RoomIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point)
      W.field.core.realDomain)
    (roomWJ : RoomIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point)
      (p.project ⁻¹' J.field.core.realDomain))
    (budget : ℕ) {r : ℕ} (γs : Fin r → Space J.m)
    (nonneg : ∀ t, 0 ≤ exponentOfCoordinates J.m (γs t))
    (slots : ∀ l : Fin (J.d + 1), ∃ j : Fin (W.d + 1),
      NearIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point) (budget + 1) budget
        (fun _ => (W.slots j).value) (fun _ x => (J.slots l).value (p.project x)))
    (monos : ∀ t : Fin r, ∃ j : Fin (W.d + 1),
      NearIn W.anchors.point ρ power (frozenSlice freeW W.anchors.point) (budget + 1) budget
        (fun _ => (W.slots j).value) (fun _ x => monomialValue J.field (γs t) (p.project x))) :
    SlotsTrack J.slots J.anchors W.slots W.anchors p.ordinary (Fin.cast p.free.symm) freeW ρ (J.indexAt D h ∘ time) power
      budget γs := by
  have hproj : p.project = ⇑(select p.ordinary (Fin.cast p.free.symm)) :=
    funext p.project_eq_select
  have tr := p.tracks_of_placement h ht aligned
  rw [hproj] at roomWJ slots monos
  choose τB hB using slots
  choose τM hM using monos
  have hσ : Function.Injective (⇑p.ordinary) := p.ordinary.injective
  have hτ : Function.Injective (Fin.cast p.free.symm) := Fin.cast_injective _
  refine ⟨τB, τM, tr, roomW, roomWJ, fun o A hle l => ⟨?_, ?_⟩,
    fun o A hle t => ⟨?_, ?_⟩⟩
  · exact (hB l).of_le (by omega) (by omega) unit
  · exact J.history.growIn_select_formed_tracking closureJ (.base l) trivial
      (fun γ hγ => ((Set.mem_empty_iff_false γ).mp hγ).elim) hσ hτ freeJ freeW hfree tr
      lim unit roomWJ o
  · exact (hM t).of_le (by omega) (by omega) unit
  · exact J.history.growIn_select_formed_tracking closureJ (.monomial (γs t)) trivial
      (fun γ hγ => by
        rw [Set.mem_singleton_iff.mp hγ]
        exact monomial_boundedNear (J.slots 0) J.anchors (γs t) (nonneg t))
      hσ hτ freeJ freeW hfree tr lim unit roomWJ o

#print axioms LiftRequest.inputsAtAnchor_opening
#print axioms CommonInputs.tracks_of_placement
#print axioms slotsTrack_of_placement

end Hilbert16.CleanRoom
