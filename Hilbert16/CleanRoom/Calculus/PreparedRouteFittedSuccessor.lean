import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalFront
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalSuccessor
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalTaylorLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact rank descent from the selected fitted comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The selected fitted maps supply the normalized physical line jets.
The differentiated comparison and the implicit width use the same
reference samples. Source: `05-elimination.tex:741–802`. -/
theorem prepared_physical_quotient_jets_of_fitted_maps (Y I J : PreparedEndpoint later source)
    (i : Fin (Y.d+1)) (positive : (Y.slots i).Positive)
    (w : Fin (I.d+1)) (widthPositive : (I.slots w).Positive)
    (widthSupport : ∀ side ν, ((I.slots w).core.tree.array side).coeff ν ≠ 0 → 0 < ν)
    (ξ : Fin (Y.n+Y.k)) (ζ : Fin (I.n+I.k)) (z : Fin J.n)
    (read : Space (I.n+I.k) → Space (Y.n+Y.k)) (aug : Space (J.n+J.k) → Space (I.n+I.k))
    (augAn : ∀ a, AnalyticAt ℝ aug (J.anchors.point a))
    (liftAn : ∀ a, AnalyticAt ℝ (read ∘ aug) (J.anchors.point a))
    (inAug : ∀ a, aug (J.anchors.point a) ∈ (I.slots 0).core.realDomain)
    (clock widthClock : ℕ → ℕ) (grows : StrictMono clock) (widthGrows : StrictMono widthClock)
    (selectedHit : ∀ a, read (aug (J.anchors.point a)) = Y.anchors.point (clock a))
    (ordinary : Tendsto (fun a => packetOrdinaryInput (aug (J.anchors.point a))) atTop (𝓝 I.b))
    (free : ∀ a, packetFreeInput (aug (J.anchors.point a)) = packetFreeInput (I.anchors.point (widthClock a)))
    (σ : ℕ → ℝ) (p accuracy : ℕ) (high : 1 < p) (large : p < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (widthPos : ∀ a, 0 < (I.slots w).value (aug (J.anchors.point a)))
    (widthLimit : Tendsto (fun a => (I.slots w).value (aug (J.anchors.point a)) / σ a) atTop (𝓝 1))
    (retained : ∀ i, i ≠ ξ → ∃ j, j ≠ ζ ∧ ∀ x, read x i = x j)
    (regular : ∀ x ∈ (J.slots 0).core.realDomain,
      ambientJet (List.replicate (p-1) ξ) (Y.slots i).value (read (aug x)) = aug x ζ)
    (equation : ∀ x ∈ (J.slots 0).core.realDomain,
      aug x ζ = (I.slots w).value (aug x) * x (Fin.castAdd J.k z))
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (u : ℝ)
    (direction : ∀ q < p, Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q ξ) (Y.slots i).value (Y.anchors.point (clock a)) /
        σ a ^ (p-q)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)))
    (topLimit : Tendsto (fun a => ambientJet (List.replicate p ξ) (Y.slots i).value
      (Y.anchors.point (clock a))) atTop (𝓝 top))
    (K : ℝ) (hK : 0 < K) :
    let line (a : ℕ) (t : ℝ) := J.anchors.point a + t • Pi.single (Fin.castAdd J.k z) 1
    let g (a : ℕ) := aug ∘ line a
    (∀ᶠ a in atTop, ∀ q, 0 < q → q < p →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ζ • Pi.single ζ 1‖ ≤ K * σ a ^ accuracy) →
    ∀ q < p, Tendsto (fun a => iteratedDeriv q (fun t : ℝ =>
      let x := J.anchors.point a + t • Pi.single (Fin.castAdd J.k z) 1
      (Y.slots i).value (read (aug x)) / (I.slots w).value (aug x) ^ p) 0) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)) := by
  dsimp only
  intro comparison
  let width := (I.slots w).value
  let G := (Y.slots i).value
  let x (a : ℕ) := aug (J.anchors.point a)
  let y (a : ℕ) := Y.anchors.point (clock a)
  have wAn (a : ℕ) : AnalyticAt ℝ width (x a) :=
    (I.slots w).analytic _ ((I.chain.ready.1.2.2.2 w).symm.subset (inAug a))
  have currentWidthAn (a : ℕ) : AnalyticAt ℝ (width ∘ aug) (J.anchors.point a) :=
    (show AnalyticAt ℝ width (aug (J.anchors.point a)) from wAn a).comp (augAn a)
  have gDomain (a : ℕ) : y a ∈ (Y.slots i).core.realDomain :=
    (Y.chain.ready.1.2.2.2 i).symm.subset (Y.anchors.admissible (clock a))
  have gAn (a : ℕ) : AnalyticAt ℝ G (y a) := (Y.slots i).analytic _ (gDomain a)
  have strictJets (q : ℕ) : Tendsto (fun a => iteratedFDeriv ℝ q width (x a)) atTop (𝓝 0) :=
    selected_strict_operator_jets (B := I.anchors) (I.chain.ready.1.1.complex w)
      (I.chain.ready.1.2.2.1 w) (fun _ _ => rfl) widthPositive widthSupport x widthClock widthGrows
      ordinary free (Eventually.of_forall wAn) q
  have bounds (word : List (Fin (Y.n+Y.k))) := selected_positive_operator_jets
    (B := Y.anchors) (Y.chain.ready.1.1.complex i) (Y.chain.ready.1.2.2.1 i) (fun _ _ => rfl)
    positive y clock grows (Y.anchors.ordinary_converges.comp grows.tendsto_atTop)
    (fun _ => rfl) (Eventually.of_forall gAn) word (p-1)
  obtain ⟨K₀, _, payG⟩ := bounds []
  obtain ⟨K₁, _, payF⟩ := bounds (List.replicate (p-1) ξ)
  let B := max K (max K₀ K₁)
  have hB := hK.trans_le (le_max_left K (max K₀ K₁))
  obtain ⟨other, front⟩ := prepared_physical_front Y J i ξ ζ z read aug width σ p accuracy (by omega)
    pos decay augAn liftAn wAn widthLimit (fun q _ _ => strictJets q) retained regular equation K comparison
  exact prepared_physical_taylor_limits Y J i ξ z (read ∘ aug) (width ∘ aug) clock σ p accuracy
    high large pos decay widthPos liftAn currentWidthAn selectedHit gDomain
    top nonzero γ u B hB direction topLimit
    (payG.mono fun a h q hq => (h q (by omega)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (payF.mono fun a h q hq => (h q (by omega)).trans ((le_max_right _ _).trans (le_max_right _ _)))
    (fun q hq le => (front q hq le).1)
    (other.mono fun a h q hq le => (h q hq le).trans
      (mul_le_mul_of_nonneg_right (show K ≤ B from le_max_left _ _) (pow_nonneg (pos a).le _)))
    widthLimit (fun q hq le => (front q hq le).2)

/-- The selected fitted comparison supplies the calibrated rank exit.
All derivatives are taken on the actual original or corrected charts.
The width and scalar bounds are read from their prepared positive slots.
Source: `05-elimination.tex:741–816,1098–1125`. -/
theorem prepared_exact_successor_of_fitted_comparison (E Y I J : PreparedEndpoint later source)
    (dimension : E.n ≤ n) (count : J.n = E.n) (hit : J.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (formation : PreparedFormationOn later source)
    (i : Fin (Y.d+1)) (positive : (Y.slots i).Positive)
    (w : Fin (I.d+1)) (widthPositive : (I.slots w).Positive)
    (widthSupport : ∀ side ν, ((I.slots w).core.tree.array side).coeff ν ≠ 0 → 0 < ν)
    (ξ : Fin (Y.n+Y.k)) (ζ : Fin (I.n+I.k)) (z : Fin J.n)
    (read : Space (I.n+I.k) → Space (Y.n+Y.k)) (aug : Space (J.n+J.k) → Space (I.n+I.k))
    (augAn : ∀ a, AnalyticAt ℝ aug (J.anchors.point a))
    (liftAn : ∀ a, AnalyticAt ℝ (read ∘ aug) (J.anchors.point a))
    (inAug : ∀ a, aug (J.anchors.point a) ∈ (I.slots 0).core.realDomain)
    (clock widthClock : ℕ → ℕ) (grows : StrictMono clock) (widthGrows : StrictMono widthClock)
    (selectedHit : ∀ a, read (aug (J.anchors.point a)) = Y.anchors.point (clock a))
    (ordinary : Tendsto (fun a => packetOrdinaryInput (aug (J.anchors.point a))) atTop (𝓝 I.b))
    (free : ∀ a, packetFreeInput (aug (J.anchors.point a)) = packetFreeInput (I.anchors.point (widthClock a)))
    (σ : ℕ → ℝ) (p accuracy : ℕ) (high : 1 < p) (large : p < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (widthPos : ∀ a, 0 < (I.slots w).value (aug (J.anchors.point a)))
    (widthLimit : Tendsto (fun a => (I.slots w).value (aug (J.anchors.point a)) / σ a) atTop (𝓝 1))
    (retained : ∀ i, i ≠ ξ → ∃ j, j ≠ ζ ∧ ∀ x, read x i = x j)
    (regular : ∀ x ∈ (J.slots 0).core.realDomain,
      ambientJet (List.replicate (p-1) ξ) (Y.slots i).value (read (aug x)) = aug x ζ)
    (equation : ∀ x ∈ (J.slots 0).core.realDomain,
      aug x ζ = (I.slots w).value (aug x) * x (Fin.castAdd J.k z))
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (survives : ∃ q < p-1, γ q ≠ 0) (u : ℝ)
    (direction : ∀ q < p, Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q ξ) (Y.slots i).value (Y.anchors.point (clock a)) /
        σ a ^ (p-q)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)))
    (topLimit : Tendsto (fun a => ambientJet (List.replicate p ξ) (Y.slots i).value
      (Y.anchors.point (clock a))) atTop (𝓝 top))
    (η : Space J.m) (bounded : BoundedNear J.anchors.point J.b
      (value J.slots (.mul (.base 0) (.monomial (-η)))))
    (identity : ∀ x ∈ (J.slots 0).core.realDomain,
      value J.slots (.mul (.base 0) (.monomial (-η))) x =
        (Y.slots i).value (read (aug x)) / (I.slots w).value (aug x) ^ p)
    (K : ℝ) (hK : 0 < K) :
    let line (a : ℕ) (t : ℝ) := J.anchors.point a + t • Pi.single (Fin.castAdd J.k z) 1
    let g (a : ℕ) := aug ∘ line a
    (∀ᶠ a in atTop, ∀ q, 0 < q → q < p →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ζ • Pi.single ζ 1‖ ≤ K * σ a ^ accuracy) →
    PreparedExactSuccessor E p := by
  dsimp only
  intro comparison
  have limits := prepared_physical_quotient_jets_of_fitted_maps Y I J i positive w widthPositive widthSupport
    ξ ζ z read aug augAn liftAn inAug clock widthClock grows widthGrows selectedHit ordinary free σ p accuracy
    high large pos decay widthPos widthLimit retained regular equation top nonzero γ u direction topLimit K hK
    comparison
  exact prepared_exact_successor_of_physical_limits E J dimension count hit rootZero formation η bounded p high z top
    nonzero γ survives u ((Y.slots i).value ∘ read ∘ aug) ((I.slots w).value ∘ aug) identity limits

#print axioms prepared_physical_quotient_jets_of_fitted_maps
#print axioms prepared_exact_successor_of_fitted_comparison

end Hilbert16.CleanRoom.Route
