import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalTaylorLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ImplicitWidthCurve
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
/-! # The transverse equation on a corrected prepared chart -/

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

/-- The order-one equation for the fitted width determines the
normalized transverse and width jets on the selected corrected lines.
The other original coordinates inherit the actual comparison on the
augmented chart through their retained coordinate readings.
Source: `05-elimination.tex:741–772,818–868`. -/
theorem prepared_physical_front {M : ℕ} (Y E : PreparedEndpoint later source)
    (slot : Fin (Y.d+1)) (ξ : Fin (Y.n+Y.k)) (ζ : Fin M) (z : Fin E.n)
    (read : Space M → Space (Y.n+Y.k)) (aug : Space (E.n+E.k) → Space M)
    (w₀ : Space M → ℝ) (σ : ℕ → ℝ) (p accuracy : ℕ) (large : 1 < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (augAn : ∀ a, AnalyticAt ℝ aug (E.anchors.point a))
    (liftAn : ∀ a, AnalyticAt ℝ (read ∘ aug) (E.anchors.point a))
    (widthAn : ∀ a, AnalyticAt ℝ w₀ (aug (E.anchors.point a)))
    (widthLimit : Tendsto (fun a => w₀ (aug (E.anchors.point a)) / σ a) atTop (𝓝 1))
    (widthStrict : ∀ q, 0 < q → q < p →
      Tendsto (fun a => iteratedFDeriv ℝ q w₀ (aug (E.anchors.point a))) atTop (𝓝 0))
    (retained : ∀ i, i ≠ ξ → ∃ j, j ≠ ζ ∧ ∀ x, read x i = x j)
    (regular : ∀ x ∈ (E.slots 0).core.realDomain,
      ambientJet (List.replicate (p-1) ξ) (Y.slots slot).value (read (aug x)) = aug x ζ)
    (equation : ∀ x ∈ (E.slots 0).core.realDomain,
      aug x ζ = w₀ (aug x) * x (Fin.castAdd E.k z)) (K : ℝ) :
    let line (a : ℕ) (t : ℝ) := E.anchors.point a + t • Pi.single (Fin.castAdd E.k z) 1
    let g (a : ℕ) := aug ∘ line a
    let gx (a : ℕ) := read ∘ g a
    (∀ᶠ a in atTop, ∀ q, 0 < q → q < p →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ζ • Pi.single ζ 1‖ ≤ K * σ a ^ accuracy) →
    (∀ᶠ a in atTop, ∀ q, 0 < q → q < p →
      ‖iteratedDeriv q (gx a) 0 - iteratedDeriv q (gx a) 0 ξ • Pi.single ξ 1‖ ≤ K * σ a ^ accuracy) ∧
    ∀ q, 0 < q → q < p →
      Tendsto (fun a => iteratedDeriv q
        (ambientJet (List.replicate (p-1) ξ) (Y.slots slot).value ∘ gx a) 0 / σ a)
          atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun a => iteratedDeriv q (w₀ ∘ g a) 0 / σ a) atTop (𝓝 0) := by
  dsimp only
  intro small
  let j := Fin.castAdd E.k z
  let dir : Space (E.n+E.k) := Pi.single j 1
  let v : Space M := Pi.single ζ 1
  let line (a : ℕ) (t : ℝ) := E.anchors.point a + t • dir
  let g (a : ℕ) := aug ∘ line a
  let gx (a : ℕ) := read ∘ g a
  let h (a : ℕ) (t : ℝ) := g a t ζ
  let u (a : ℕ) := E.anchors.point a j
  let D := ambientJet (List.replicate (p-1) ξ) (Y.slots slot).value
  have atZero (a : ℕ) : line a 0 = E.anchors.point a := by simp [line]
  have here (a : ℕ) : g a 0 = aug (E.anchors.point a) := congrArg aug (atZero a)
  have lineAn (a : ℕ) : AnalyticAt ℝ (line a) 0 := by
    change AnalyticAt ℝ (fun t : ℝ => E.anchors.point a +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) t) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have gAn (a : ℕ) : AnalyticAt ℝ (g a) 0 := by
    have an : AnalyticAt ℝ aug (line a 0) := by rw [atZero]; exact augAn a
    exact an.comp (lineAn a)
  have gxAn (a : ℕ) : AnalyticAt ℝ (gx a) 0 := by
    have an : AnalyticAt ℝ (read ∘ aug) (line a 0) := by rw [atZero]; exact liftAn a
    exact an.comp (lineAn a)
  have inside (a : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), line a t ∈ (E.slots 0).core.realDomain := by
    apply (lineAn a).continuousAt.tendsto.eventually
    apply (E.slots 0).core.realDomain_open.mem_nhds
    rw [atZero]
    exact E.anchors.admissible a
  have actualEq (a : ℕ) : h a =ᶠ[𝓝 0] fun t => w₀ (g a t) * (u a + t) := by
    filter_upwards [inside a] with t ht
    have eq := equation (line a t) ht
    change h a t = w₀ (g a t) * line a t j at eq
    simpa [line, dir, u] using eq
  have readD (a : ℕ) : D ∘ gx a =ᶠ[𝓝 0] h a :=
    (inside a).mono fun t ht => regular (line a t) ht
  have hDeriv (a q : ℕ) : iteratedDeriv q (h a) 0 = iteratedDeriv q (g a) 0 ζ :=
    iteratedDeriv_linear_postcomp (g a) (ContinuousLinearMap.proj ζ) q (gAn a).contDiffAt
  have other (q : ℕ) (hq : 0 < q) (le : q ≤ p-1) : Tendsto (fun a => (σ a)⁻¹ •
      (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v)) atTop (𝓝 0) := by
    have lim : Tendsto (fun a => K * σ a ^ (accuracy-1)) atTop (𝓝 0) := by
      simpa only [zero_pow (show accuracy-1 ≠ 0 by omega), mul_zero] using
        (decay.pow (accuracy-1)).const_mul K
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [small] with a ha
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pos a), hDeriv]
    calc (σ a)⁻¹ * ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ζ • v‖
        ≤ (σ a)⁻¹ * (K * σ a ^ accuracy) :=
          mul_le_mul_of_nonneg_left (ha q hq (by omega)) (inv_nonneg.mpr (pos a).le)
      _ = K * σ a ^ (accuracy-1) := by
        have power : σ a ^ accuracy = σ a ^ (accuracy-1) * σ a := by
          rw [← pow_succ, show accuracy-1+1=accuracy by omega]
        rw [power]
        calc (σ a)⁻¹ * (K * (σ a ^ (accuracy-1) * σ a)) =
            K * σ a ^ (accuracy-1) * ((σ a)⁻¹ * σ a) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (pos a).ne', mul_one]
  have uLimit : Tendsto u atTop (𝓝 (E.b z)) := tendsto_pi_nhds.mp E.anchors.ordinary_converges z
  have jets := implicit_width_curve_jets w₀ g h σ u v (p-1) pos decay (E.b z) uLimit
    (fun a => by rw [here]; exact (widthAn a).contDiffAt)
    (fun a => (gAn a).contDiffAt) actualEq
    (widthLimit.congr fun a => by rw [here])
    (fun q hq le => (widthStrict q hq (by omega)).congr fun a => by rw [here]) other
  constructor
  · filter_upwards [small] with a ha q hq le
    exact (curve_remainder_of_reads read (g a) ξ ζ q (gAn a).contDiffAt
      (gxAn a).contDiffAt retained).trans (ha q hq le)
  · intro q hq le
    obtain ⟨front, width⟩ := jets q hq (by omega)
    exact ⟨front.congr (fun a => by rw [(readD a).iteratedDeriv_eq q]), width⟩

#print axioms prepared_physical_front

end Hilbert16.CleanRoom.Route
