import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.CompactComplexExtension
/-!
# Holomorphic ordinary data of a layer flag map
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {a : ℕ} {K : ScalarKernel a} {C : LayerCertificate K S}

open Set Filter Metric Hilbert16.ComplexExtension in
private theorem exists_complexExtension_near_compact_complete
    {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f U)
    {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (W : Set (Fin n → ℂ)) (V : (Fin n → ℂ) → ℂ), IsOpen W ∧
      (∀ x ∈ K, realIntoComplex x ∈ W) ∧ AnalyticOnNhd ℂ V W ∧
      ∀ x : Fin n → ℝ, realIntoComplex x ∈ W →
        x ∈ U ∧ V (realIntoComplex x) = (f x : ℂ) := by
  classical
  let A : Type := {a : Fin n → ℝ // a ∈ K}
  have hlocal (a : A) :
      ∃ (r : ℝ) (g : (Fin n → ℂ) → ℂ), 0 < r ∧
        AnalyticOnNhd ℂ g (ball (realIntoComplex a.1) r) ∧
        (∀ x ∈ ball a.1 r, x ∈ U) ∧
        ∀ x ∈ ball a.1 r, g (realIntoComplex x) = (f x : ℂ) := by
    obtain ⟨r, g, hr, hg, hreal⟩ :=
      LocalSeries.scalarLocal a.1 (hf a.1 (hKU a.2))
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU a.2))
    let s : ℝ := min r δ
    have hs : 0 < s := lt_min hr hδ
    refine ⟨s, g, hs, ?_, ?_, ?_⟩
    · intro z hz
      exact hg z (Metric.ball_subset_ball (min_le_left _ _) hz)
    · intro x hx
      exact hδsub (Metric.ball_subset_ball (min_le_right _ _) hx)
    · intro x hx
      exact hreal x (Metric.ball_subset_ball (min_le_left _ _) hx)
  choose r F hr hF hballU hreal using hlocal
  have hcover : K ⊆ ⋃ a : A, ball a.1 (r a / 2) := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    have hrx : 0 < r (⟨x, hx⟩ : A) := hr ⟨x, hx⟩
    exact Metric.mem_ball_self (by positivity)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun a : A => ball a.1 (r a / 2)) (fun _ => isOpen_ball) hcover
  let J : Type := {a : A // a ∈ s}
  let W₀ : Set (Fin n → ℂ) :=
    ⋃ j : J, ball (realIntoComplex j.1.1) (r j.1 / 2)
  have hW₀open : IsOpen W₀ := by
    apply isOpen_iUnion
    intro j
    exact isOpen_ball
  have hKW₀ : ∀ x ∈ K, realIntoComplex x ∈ W₀ := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hcx : realIntoComplex x ∈ ball (realIntoComplex a.1) (r a / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrealnorm : ‖x - a.1‖ < r a / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxa
      rw [norm_realIntoComplex_sub]
      exact hrealnorm
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hcx⟩
  have hcompat (j k : J) :
      EqOn (F j.1) (F k.1)
        (ball (realIntoComplex j.1.1) (r j.1 / 2) ∩
          ball (realIntoComplex k.1.1) (r k.1 / 2)) := by
    intro z hz
    have hzA : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hz.1
    have hzB : z ∈ ball (realIntoComplex k.1.1) (r k.1) :=
      Metric.ball_subset_ball (by linarith [hr k.1]) hz.2
    exact (Hilbert16.ComplexExtension.local_extensions_agree
      (hr j.1) (hr k.1) (hF j.1) (hF k.1) (hreal j.1) (hreal k.1)
      ⟨z, ⟨hzA, hzB⟩⟩) ⟨hzA, hzB⟩
  let V : (Fin n → ℂ) → ℂ := fun z =>
    if hz : z ∈ W₀ then
      F (Classical.choose (Set.mem_iUnion.mp hz)).1 z
    else 0
  have hVeq (z : Fin n → ℂ) (j : J) (hz : z ∈ W₀)
      (hj : z ∈ ball (realIntoComplex j.1.1) (r j.1 / 2)) :
      V z = F j.1 z := by
    simp only [V, dif_pos hz]
    exact hcompat (Classical.choose (Set.mem_iUnion.mp hz)) j
      ⟨Classical.choose_spec (Set.mem_iUnion.mp hz), hj⟩
  have hVanalytic : AnalyticOnNhd ℂ V W₀ := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    have hjbig : z ∈ ball (realIntoComplex j.1.1) (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hj
    have heventually : V =ᶠ[𝓝 z] F j.1 := by
      filter_upwards [(isOpen_ball.mem_nhds hj)] with w hw
      exact hVeq w j (Set.mem_iUnion.mpr ⟨j, hw⟩) hw
    exact (hF j.1 z hjbig).congr heventually.symm
  have hVreal (x : Fin n → ℝ) (hx : realIntoComplex x ∈ W₀) :
      x ∈ U ∧ V (realIntoComplex x) = (f x : ℂ) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have hxhalf : x ∈ ball j.1.1 (r j.1 / 2) := by
      have hjnorm : ‖realIntoComplex x - realIntoComplex j.1.1‖ < r j.1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hj
      rw [Metric.mem_ball, dist_eq_norm, ← norm_realIntoComplex_sub]
      exact hjnorm
    have hxfull : x ∈ ball j.1.1 (r j.1) :=
      Metric.ball_subset_ball (by linarith [hr j.1]) hxhalf
    refine ⟨hballU j.1 x hxfull, ?_⟩
    rw [hVeq (realIntoComplex x) j hx hj, hreal j.1 x hxfull]
  exact ⟨W₀, V, hW₀open, hKW₀, hVanalytic,
    fun x hx => hVreal x hx⟩

theorem flagOrdinaryExtension_complete (E : FlagChartExtension D)
    {f : Space n → ℝ} (hf : AnalyticOnNhd ℝ f D.ordinaryDomain) :
    Nonempty (FlagOrdinaryExtension E f) := by
  obtain ⟨W, V, hWopen, hKW, hVanalytic, hVreal⟩ :=
    exists_complexExtension_near_compact_complete D.ordinary_open hf
      (isCompact_closedBall b E.radius) (fun _ ht => E.ball_inside ht)
  refine ⟨⟨W, hWopen, ?_, V, hVanalytic, ?_⟩⟩
  · intro t ht
    change Hilbert16.ComplexExtension.realIntoComplex t ∈ W
    exact hKW t (Metric.ball_subset_closedBall ht)
  · intro t ht
    have htW : Hilbert16.ComplexExtension.realIntoComplex t ∈ W := by
      change Hilbert16.ComplexExtension.realIntoComplex t ∈ W
      exact hKW t (Metric.ball_subset_closedBall ht)
    change V (Hilbert16.ComplexExtension.realIntoComplex t) = (f t : ℂ)
    exact (hVreal t htW).2

theorem analyticOnNhd_clockOrdinaryPart_complete {r : ℕ}
    {primary : Fin r → PrimaryCombination D}
    (c : ClockExpression D r primary) :
    AnalyticOnNhd ℝ (clockOrdinaryPart c) D.ordinaryDomain := by
  cases c with
  | primary i =>
      simpa [clockOrdinaryPart] using (primary i).ordinary.analytic
  | ordinary v =>
      simpa [clockOrdinaryPart] using v.analytic

/- Proof sketch. Extend each real-analytic scalar component from the compact closed
ordinary ball by gluing local complex power-series extensions on a finite cover.
For bounded arguments, obtain real analyticity of each component by composing
the analytic vector-valued map with its coordinate projection. -/
/-- Every layer flag map has holomorphic ordinary data near the closed ordinary ball. -/
theorem nonempty_layerChartData (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D) :
    Nonempty (LayerChartData A E) := by
  classical
  have hclock : Nonempty (FlagOrdinaryExtension E
      (clockOrdinaryPart (A.clockExpression 0))) :=
    flagOrdinaryExtension_complete E
      (analyticOnNhd_clockOrdinaryPart_complete (A.clockExpression 0))
  have hbounded (j : Fin a) : Nonempty (FlagOrdinaryExtension E
      (fun t => A.boundedArguments t j)) := by
    let π : Space a →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hπ : AnalyticOnNhd ℝ π Set.univ := π.analyticOnNhd Set.univ
    have hcomp : AnalyticOnNhd ℝ (π ∘ A.boundedArguments) D.ordinaryDomain :=
      hπ.comp A.bounded_analytic (fun _ _ => Set.mem_univ _)
    apply flagOrdinaryExtension_complete E
    convert hcomp using 1
    ext t
    simp [π]
  exact ⟨{
    clock := Classical.choice hclock
    bounded := fun j => Classical.choice (hbounded j)
  }⟩

end Hilbert16.OneRateLayers
