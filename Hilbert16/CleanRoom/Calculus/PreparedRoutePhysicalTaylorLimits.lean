import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalTaylor
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalRegularTaylor
/-! # Finite jets on the calibrated prepared lines -/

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

/-- The selected scale and original directional coefficients determine
all the finite physical line limits. The correction in the other
coordinates is controlled on the very same hits as the implicit width.
Source: `05-elimination.tex:741–802`. -/
theorem prepared_physical_taylor_limits (Y E : PreparedEndpoint later source)
    (slot : Fin (Y.d+1)) (ξ : Fin (Y.n+Y.k)) (z : Fin E.n)
    (lift : Space (E.n+E.k) → Space (Y.n+Y.k)) (width : Space (E.n+E.k) → ℝ)
    (clock : ℕ → ℕ) (σ : ℕ → ℝ) (p accuracy : ℕ) (high : 1 < p) (large : p < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (wPos : ∀ a, 0 < width (E.anchors.point a))
    (liftAn : ∀ a, AnalyticAt ℝ lift (E.anchors.point a))
    (widthAn : ∀ a, AnalyticAt ℝ width (E.anchors.point a))
    (hit : ∀ a, lift (E.anchors.point a) = Y.anchors.point (clock a))
    (oldDomain : ∀ a, Y.anchors.point (clock a) ∈ (Y.slots slot).core.realDomain)
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (u : ℝ)
    (K : ℝ) (hK : 0 < K)
    (direction : ∀ q < p, Tendsto (fun a => (top⁻¹)^q *
      ambientJet (List.replicate q ξ) (Y.slots slot).value (Y.anchors.point (clock a)) /
        σ a ^ (p-q)) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)))
    (topLimit : Tendsto (fun a => ambientJet (List.replicate p ξ) (Y.slots slot).value
      (Y.anchors.point (clock a))) atTop (𝓝 top))
    (boundedG : ∀ᶠ a in atTop, ∀ q < p,
      ‖iteratedFDeriv ℝ q (Y.slots slot).value (Y.anchors.point (clock a))‖ ≤ K)
    (boundedF : ∀ᶠ a in atTop, ∀ q < p,
      ‖iteratedFDeriv ℝ q (ambientJet (List.replicate (p-1) ξ) (Y.slots slot).value)
        (Y.anchors.point (clock a))‖ ≤ K) :
    let line (a : ℕ) (t : ℝ) := E.anchors.point a + t • Pi.single (Fin.castAdd E.k z) 1
    let g (a : ℕ) := lift ∘ line a
    let w (a : ℕ) := width ∘ line a
    (∀ q, 0 < q → q < p → Tendsto (fun a => iteratedDeriv q
      (ambientJet (List.replicate (p-1) ξ) (Y.slots slot).value ∘ g a) 0 / σ a)
      atTop (𝓝 (if q=1 then 1 else 0))) →
    (∀ᶠ a in atTop, ∀ q, 0 < q → q < p →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ξ • Pi.single ξ 1‖ ≤ K * σ a ^ accuracy) →
    Tendsto (fun a => width (E.anchors.point a) / σ a) atTop (𝓝 1) →
    (∀ q, 0 < q → q < p → Tendsto (fun a => iteratedDeriv q (w a) 0 / σ a) atTop (𝓝 0)) →
    ∀ q < p, Tendsto (fun a => iteratedDeriv q
      (fun t => (Y.slots slot).value (g a t) / w a t ^ p) 0) atTop
      (𝓝 (((Polynomial.derivative^[q]) (VisibleCenter.polynomial p top top⁻¹ γ)).eval u)) := by
  dsimp only
  intro front other widthLimit widthJets
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k z) 1
  let line (a : ℕ) (t : ℝ) := E.anchors.point a + t • dir
  let g (a : ℕ) := lift ∘ line a
  let w (a : ℕ) := width ∘ line a
  let G := (Y.slots slot).value
  let poly := VisibleCenter.polynomial p top top⁻¹ γ
  let δ (q : ℕ) := top^q * ((Polynomial.derivative^[q]) poly).eval u
  have lineZero (a : ℕ) : line a 0 = E.anchors.point a := by simp [line]
  have base (a : ℕ) : g a 0 = Y.anchors.point (clock a) := by
    change lift (line a 0) = _
    rw [lineZero, hit]
  have wBase (a : ℕ) : w a 0 = width (E.anchors.point a) := congrArg width (lineZero a)
  have lineAn (a : ℕ) : AnalyticAt ℝ (line a) 0 := by
    change AnalyticAt ℝ (fun t : ℝ => E.anchors.point a +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) t) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have gAn (a : ℕ) : AnalyticAt ℝ (g a) 0 := by
    have an : AnalyticAt ℝ lift (line a 0) := by rw [lineZero]; exact liftAn a
    exact an.comp (lineAn a)
  have wAn (a : ℕ) : AnalyticAt ℝ (w a) 0 := by
    have an : AnalyticAt ℝ width (line a 0) := by rw [lineZero]; exact widthAn a
    exact an.comp (lineAn a)
  have GAn (a : ℕ) : AnalyticAt ℝ G (g a 0) := by
    rw [base]
    exact (Y.slots slot).analytic _ (oldDomain a)
  have raw (q : ℕ) (hq : q ≤ p-1) : Tendsto (fun a =>
      ambientJet (List.replicate q ξ) G (g a 0) / σ a ^ (p-q)) atTop (𝓝 (δ q)) := by
    refine ((direction q (by omega)).const_mul (top^q)).congr fun a => ?_
    rw [base, ← mul_div_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ nonzero, one_pow, one_mul]
  have normalized := normalized_regular_taylor G g w ξ σ p (p-1) accuracy
    (by omega) (by omega) large pos decay (fun a => by rw [wBase]; exact wPos a)
    gAn wAn GAn top nonzero δ K hK raw
    (topLimit.congr fun a => by rw [base])
    (boundedG.mono fun a h q hq => by rw [base]; exact h q (by omega))
    (boundedF.mono fun a h q hq => by rw [base]; exact h q (by omega))
    (fun q hq le => front q hq (by omega))
    (other.mono fun a h q hq le => h q hq (by omega))
    (widthLimit.congr fun a => congrArg (· / σ a) (wBase a).symm)
    (fun q hq le => widthJets q hq (by omega))
  intro q hq
  have coefficient : δ q * (top⁻¹)^q = ((Polynomial.derivative^[q]) poly).eval u := by
    unfold δ
    rw [mul_comm (top^q), mul_assoc, ← mul_pow, mul_inv_cancel₀ nonzero, one_pow, mul_one]
  simpa only [coefficient] using normalized q (by omega)

#print axioms prepared_physical_taylor_limits

end Hilbert16.CleanRoom.Route
