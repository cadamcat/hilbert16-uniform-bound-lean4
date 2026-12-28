import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestStart
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! # The prepared root test with added passive ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.FlagSequences Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {m n k q : ℕ} {F : FlagSignature m k}

private def prependOrdinaryFlag (O : OrdinaryFlag F n) (x : ℕ → Space q)
    (small : Tendsto x atTop (𝓝 0)) : OrdinaryFlag F (q+n) := by
  let π := coordinatePullback (Fin.natAdd q : Fin n → Fin (q+n)) (id : Fin m → Fin m)
  refine {
    sequence := O.sequence
    ordinary := fun a => Fin.append (x a) (O.ordinary a)
    ordinaryLimit := Fin.append (0 : Space q) O.ordinaryLimit
    ordinary_converges := ?_
    chart := π ⁻¹' O.chart
    chart_open := O.chart_open.preimage π.continuous
    selected_inside := ?_
    backgroundValue := fun i => O.backgroundValue i ∘ π
    background_analytic := fun i z hz => (O.background_analytic i (π z) hz).comp (π.analyticAt z)
    background_identity := ?_ }
  · apply tendsto_pi_nhds.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [Fin.append_left, Pi.zero_apply] using tendsto_pi_nhds.mp small i
    · simpa only [Fin.append_right] using tendsto_pi_nhds.mp O.ordinary_converges i
  · intro a
    change π (Fin.append (Fin.append (x a) (O.ordinary a)) (O.sequence.scale a)) ∈ O.chart
    simpa only [π, coordinatePullback_append, Function.comp_def, Fin.append_right, id_eq] using O.selected_inside a
  · intro a i hi
    simpa only [Function.comp_def, π, coordinatePullback_append, Fin.append_right, id_eq] using
      O.background_identity a i hi

/-- The selected flag acquires a leading block of passive ordinary
inputs. It keeps all its original scale values and dependent rows.
Source: `02-flags.tex:94–130`; `04-calculus.tex:1107–1127`. -/
def preparedLeadingPassiveSaturation (O : OrdinaryFlag F n) (sat : Saturated O.sequence)
    (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) : FlagSaturation O where
  scaleCount := m
  freeCount := k
  ordinaryCount := q+n
  signature := F
  flag := prependOrdinaryFlag (restrictFlag O s grows) x small
  subsequence := s
  strictMono := grows
  oldNode := (OrderIso.refl _).toOrderEmbedding
  old_scale _ _ := rfl
  old_dependent _ h := h
  old_background _ _ _ := rfl
  old_coefficient _ _ _ := rfl
  no_new_old_terms _ _ j outside := (outside ⟨j, rfl⟩).elim
  saturated := sat.reindex s grows
  retainedOrdinary := Fin.natAddEmb q
  retained_values a i := Fin.append_right (x a) (O.ordinary (s a)) i

/-- The leading passive block qualifies for the original root retest.
There are no new dependent rows and its added limiting inputs are zero.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:256–262`. -/
theorem preparedLeadingPassiveSaturation_eligible (O : OrdinaryFlag F n) (sat : Saturated O.sequence)
    (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) :
    let S := preparedLeadingPassiveSaturation O sat s grows x small
    FloorPlan.eligible S (OrderIso.refl _).toOrderEmbedding := by
  intro S
  refine ⟨fun _ => rfl, ⟨univ, isOpen_univ, mem_univ _, ?_⟩, ?_, ?_, ?_⟩
  · intro i outside
    exact (outside ⟨i, rfl⟩).elim
  · intro i
    change q+i.val = (q+n-n)+i.val
    omega
  · intro j fresh
    change Fin.append (0 : Space q) O.ordinaryLimit j = 0
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left, Pi.zero_apply]
    | right i => exact (fresh ⟨i, rfl⟩).elim
  · intro i outside
    exact (outside ⟨i, rfl⟩).elim

variable {T : Type} {b : Space n} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}

/-- Test the selected leading passive coordinates at the primitive
root. The chosen native test has its own prepared record and reads the
prescribed passive samples on its exact root clock.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:256–262`. -/
theorem prepared_root_test_with_leading_passive (prepared : Joint.PreparedEligible (P := P) (A := A) flag e)
    (positive : P.Positive) (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) :
    let O := packetOrdinaryFlag P.core A
    let S := preparedLeadingPassiveSaturation O A.flag_saturated s grows x small
    ∃ tested : Joint.PreparedTested (P := P) (A := A) flag e S (OrderIso.refl _).toOrderEmbedding,
      ∀ a i, tested.regime.point a (Fin.castAdd k (Fin.castAdd n i)) = x (a + tested.offset) i := by
  intro O S
  obtain ⟨test⟩ := prepared S (OrderIso.refl _).toOrderEmbedding positive
    (preparedLeadingPassiveSaturation_eligible O A.flag_saturated s grows x small)
  refine ⟨test, fun a i => ?_⟩
  rw [test.point_eq a]
  let a' := a + test.offset
  change Fin.append (Fin.append (x a') (O.ordinary (s a')))
    (fun j : Fin k => O.sequence.scale (s a') (F.freeNode j)) (Fin.castAdd k (Fin.castAdd n i)) = x a' i
  rw [Fin.append_left, Fin.append_left]

#print axioms preparedLeadingPassiveSaturation_eligible
#print axioms prepared_root_test_with_leading_passive

/-- At the prepared passive root, the original finite calculation
starts on its actual retained coordinates and its exact selected clock.
Source: `04-calculus.tex:1107–1127`; `05-elimination.tex:256–262`. -/
theorem prepared_retest_start_with_leading_passive
    {source : RootCertificate P A} {later : LaterWordsFamily}
    (prepared : Joint.PreparedEligible (P := P) (A := A) flag e)
    (positive : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (ready : PreparedRawReady (@later m n k b) (fun _ : Fin 1 => P))
    (s : ℕ → ℕ) (grows : StrictMono s) (x : ℕ → Space q) (small : Tendsto x atTop (𝓝 0)) :
    let O := packetOrdinaryFlag P.core A
    let S := preparedLeadingPassiveSaturation O A.flag_saturated s grows x small
    let free := (OrderIso.refl (Fin k)).toOrderEmbedding
    let eligible := preparedLeadingPassiveSaturation_eligible O A.flag_saturated s grows x small
    let I := (PreparedChain.start (source := source) (Origin.initial positive record) rfl ready).endpoint
    ∃ tested : Joint.PreparedTested (P := P) (A := A) flag e S free,
      let J := (PreparedChain.startRetested (source := source) (.ofTest eligible tested)
        (tested.ready (@later _ _ _ _))).endpoint
      ∃ retain : PreparedRetention I J,
        retain.Chronological tested.anchorMap.subsequence ∧
          ∀ a i, J.anchors.point a (Fin.castAdd k (Fin.castAdd n i)) = x (a + tested.offset) i := by
  intro O S free eligible I
  obtain ⟨test, values⟩ := prepared_root_test_with_leading_passive prepared positive s grows x small
  exact ⟨test, preparedSelectedRootRetention (source := source) positive record ready S free eligible test,
    preparedSelectedRootRetention_chronological (source := source) positive record ready S free eligible test, values⟩

#print axioms prepared_retest_start_with_leading_passive

end Hilbert16.CleanRoom.Route
