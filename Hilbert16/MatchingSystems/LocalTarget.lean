import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.FirstPoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordMinorChart
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Flows.RealAnalyticFlow
import Hilbert16.MatchingSystems.FiberCharts
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.MatchingSystems.TargetRank
import Hilbert16.MatchingSystems.WordGeometry
import Hilbert16.Rotation.PolynomialVariation
/-!
# Fiber points near a target representation

Moving the endpoint cuts along a periodic trajectory keeps every link mismatch zero, so the
cuts give a family of fiber points with first endpoint on the trajectory. At a regular fiber
point this family fills the fiber near the target: its differential is injective into the
kernel, whose dimension equals the number of links.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- Endpoints proposed along the actual subarc keep the flow mismatch zero. -/
theorem link_mismatch_sliding {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) {a b : ℝ} (hab : a < b)
    (G : EndpointFlowGerm V (endpointPair (z a) (z b)))
    (hduration : G.time (endpointPair (z a) (z b)) = b - a)
    (hfollows : ∀ t ∈ Icc (0 : ℝ) (b - a), G.flow (endpointPair (z a) (z b)) t = z (a + t)) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), endpointPair (z (a + q.1)) (z (b + q.2)) ∈ G.room ∧
      G.mismatch (endpointPair (z (a + q.1)) (z (b + q.2))) = 0 := by
  have hV := polynomial_contDiff_one V
  have hzc := Hilbert16.Flows.IsSolution.continuous hz
  set X : ℝ × ℝ → Space 4 := fun q => endpointPair (z (a + q.1)) (z (b + q.2)) with hX
  have hXc : Continuous X := by
    have h1 : Continuous fun q : ℝ × ℝ => z (a + q.1) :=
      hzc.comp (continuous_const.add continuous_fst)
    have h2 : Continuous fun q : ℝ × ℝ => z (b + q.2) :=
      hzc.comp (continuous_const.add continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst.comp h1
    · exact continuous_snd.comp h1
    · exact continuous_fst.comp h2
    · exact continuous_snd.comp h2
  have hX0 : X (0, 0) = endpointPair (z a) (z b) := by simp [X]
  have hroom : endpointPair (z a) (z b) ∈ G.room := G.contains
  have hXroom : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)), X q ∈ G.room :=
    hXc.continuousAt.eventually_mem (by rw [hX0]; exact G.room_open.mem_nhds hroom)
  -- the clock is strictly monotone along the trajectory near the hitting time
  set ρ := physicalClock G.horizontalClock with hρ
  have hhit0 : G.flow (endpointPair (z a) (z b)) (G.time (endpointPair (z a) (z b))) = z b := by
    have hf := hfollows (b - a) ⟨by linarith, le_rfl⟩
    rw [show a + (b - a) = b by ring] at hf
    rw [hduration, hf]
  have htrans : ρ (V.toFun (z b)) ≠ 0 := by
    have := G.transverse_hit _ hroom
    rwa [hhit0] at this
  set c := ρ (V.toFun (z b)) with hc
  have hgd : ∀ t, HasDerivAt (fun s => c * ρ (z s)) (c * ρ (V.toFun (z t))) t := by
    intro t
    have := (clockFunctional G.horizontalClock).hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa [clockFunctional_apply, hρ] using this.const_mul c
  have hpos : ∀ᶠ t in 𝓝 b, 0 < c * ρ (V.toFun (z t)) := by
    have hcont : Continuous fun t => c * ρ (V.toFun (z t)) := by
      have : Continuous fun t => clockFunctional G.horizontalClock (V.toFun (z t)) :=
        (clockFunctional G.horizontalClock).continuous.comp
          ((Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp hzc)
      simpa [clockFunctional_apply, hρ] using this.const_mul c
    exact hcont.continuousAt.eventually (lt_mem_nhds (by
      show 0 < c * c
      exact mul_self_pos.mpr htrans))
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff_ball.mp hpos
  have hmono : StrictMonoOn (fun s => c * ρ (z s)) (Metric.ball b η) := by
    apply strictMonoOn_of_deriv_pos (convex_ball b η)
    · exact fun t _ => (hgd t).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hgd t).deriv]
      exact hηball t (interior_subset ht)
  -- the hitting time depends continuously on the proposed endpoints
  have htime : ContinuousAt (fun q => G.time (X q)) (0, 0) := by
    exact ContinuousAt.comp_of_eq (G.time_analytic _ hroom).continuousAt hXc.continuousAt hX0
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      a + q.1 + G.time (X q) ∈ Metric.ball b η ∧ b + q.2 ∈ Metric.ball b η := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => a + q.1 + G.time (X q)) (0, 0) :=
      (continuousAt_const.add continuousAt_fst).add htime
    have h2 : ContinuousAt (fun q : ℝ × ℝ => b + q.2) (0, 0) :=
      continuousAt_const.add continuousAt_snd
    have hv1 : a + ((0 : ℝ), (0 : ℝ)).1 + G.time (X (0, 0)) = b := by
      rw [hX0, hduration]; simp
    have hv2 : b + ((0 : ℝ), (0 : ℝ)).2 = b := by simp
    exact (h1.eventually_mem (by rw [hv1]; exact Metric.ball_mem_nhds b hη)).and
      (h2.eventually_mem (by rw [hv2]; exact Metric.ball_mem_nhds b hη))
  filter_upwards [hXroom, hnear] with q hq ⟨h1, h2⟩
  refine ⟨hq, ?_⟩
  -- the germ flow is the trajectory itself
  have hsol : ∀ t ∈ Icc (0 : ℝ) (G.time (X q)), G.flow (X q) t = z (a + q.1 + t) := by
    have hshift := IsSolution.shift hz (a + q.1)
    have heqOn := Hilbert16.Flows.PolynomialVectorField.eqOn_of_hasDerivAt_Icc V hV
      (γ := G.flow (X q)) (δ := fun s => z (a + q.1 + s)) (a := 0) (b := G.time (X q))
      (fun t ht => (G.solution _ hq t ht).continuousAt.continuousWithinAt)
      (fun t ht => G.solution _ hq t (Ico_subset_Icc_self ht))
      (fun t _ => (hshift t).continuousAt.continuousWithinAt)
      (fun t _ => hshift t)
      (by rw [G.initial _ hq]; simp [X, leftEndpoint_endpointPair])
    exact fun t ht => heqOn ht
  have hpos' := G.time_positive _ hq
  have hend : G.flow (X q) (G.time (X q)) = z (a + q.1 + G.time (X q)) :=
    hsol _ ⟨hpos'.le, le_rfl⟩
  have hclock : ρ (z (a + q.1 + G.time (X q))) = ρ (z (b + q.2)) := by
    have := G.hitting _ hq
    rw [hend] at this
    simpa [X, rightEndpoint_endpointPair] using this
  have heqt : a + q.1 + G.time (X q) = b + q.2 := by
    apply hmono.injOn h1 h2
    simp only
    rw [hclock]
  show physicalClock (!G.horizontalClock) (rightEndpoint (X q)) -
    physicalClock (!G.horizontalClock) (G.flow (X q) (G.time (X q))) = 0
  rw [hend, heqt]
  simp [X, rightEndpoint_endpointPair]

theorem endpointVector_wordEndpoint {k : ℕ} (e : Space (2 * k)) :
    endpointVector k (fun j => wordEndpoint e j) = e := by
  funext i
  simp only [endpointVector, wordEndpoint]
  split_ifs with h
  · congr 1; ext; simp; omega
  · congr 1; ext; simp; omega

/-- Periodicity identifies the time after the closing link with the start of the first one. -/
theorem WordRepresentation.curve_next {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (j : Fin W.links) (u : ℝ) :
    R.curve (R.time (cyclicNext j).castSucc + u) = R.curve (R.time j.succ + u) := by
  by_cases h : j.val + 1 < W.links
  · have hn : cyclicNext j = ⟨j.val + 1, h⟩ :=
      Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt h])
    rw [hn]
    congr 3
  · have hj : j.val + 1 = W.links := by omega
    have hn : cyclicNext j = ⟨0, W.nonempty⟩ := Fin.ext (by simp [cyclicNext, hj])
    rw [hn]
    have h0 : (⟨0, W.nonempty⟩ : Fin W.links).castSucc = 0 := Fin.ext rfl
    have hl : j.succ = Fin.last W.links := Fin.ext (by simp [hj])
    rw [h0, hl, R.time_first, R.time_last, zero_add, add_comm]
    exact (R.periodic u).symm

/-- On the auxiliary graph, the word equations are the reduced link rows. -/
theorem equation_on_graph (W : WordMatchingSystem) (p : Space W.parameters)
    (u : Space (2 * W.links)) (hu : Fin.append p u ∈ W.graph.base)
    (hdu : Fin.append p (Fin.append u (W.graph.branch (Fin.append p u))) ∈ W.system.domain) :
    W.system.equation (Fin.append p (Fin.append u (W.graph.branch (Fin.append p u)))) =
      Fin.append (reducedRows W p u) 0 := by
  rw [W.equations p u _ hdu, (W.graph.tied _ hu).2]
  congr 1
  funext j
  rw [W.output_identity p u hu j, W.argument_identity p u hu j]
  exact ((W.letter j).presentation.tied_identity _ (W.base_admissible p u hu j)).symm

theorem IsSolution.contDiff_one {V : PolynomialVectorField} {z : ℝ → Plane}
    (hz : IsSolution V z) : ContDiff ℝ 1 z := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hz t).differentiableAt, ?_⟩
  have : deriv z = fun t => V.toFun (z t) := funext fun t => (hz t).deriv
  rw [this]
  exact (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous.comp
    (Hilbert16.Flows.IsSolution.continuous hz)

/-- Near a target representation in a regular minor chart, every fiber point has its first
endpoint on the target orbit. -/
theorem word_target_local_curve {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (M : WordMinorChart W) (hx : x ∈ M.system.fiber (W.parameter V)) :
    ∃ O : Set (Space (2 * W.links + W.auxiliary)), IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, y ∈ M.system.fiber (W.parameter V) → W.firstPoint y ∈ C := by
  set p := W.parameter V with hp
  set e₀ := W.endpoints x with he₀
  set v₀ : Space W.auxiliary := fun i => x (Fin.natAdd (2 * W.links) i) with hv₀
  have hxe : Fin.append e₀ v₀ = x := Fin.append_castAdd_natAdd
  -- the word data at the target
  have hdom : Fin.append p x ∈ W.system.domain := R.zero.1
  have hzero : W.system.equation (Fin.append p x) = 0 := R.zero.2
  have hdom' : Fin.append p (Fin.append e₀ v₀) ∈ W.system.domain := by rw [hxe]; exact hdom
  have hbase : Fin.append p e₀ ∈ W.graph.base := R.graph_base
  have hamb : Fin.append (Fin.append p e₀) v₀ ∈ W.graph.ambient := W.domain_graph p e₀ v₀ hdom'
  have hG0 : W.graph.equation (Fin.append (Fin.append p e₀) v₀) = 0 := by
    have h := W.equations p e₀ v₀ hdom'
    rw [hxe, hzero] at h
    funext i
    have := congrFun h (Fin.natAdd W.links i)
    simpa using this.symm
  have hv₀b : v₀ = W.graph.branch (Fin.append p e₀) := W.graph.unique _ hbase v₀ hamb hG0
  -- the regular level set of the chart
  set f : Space (2 * W.links + W.auxiliary) → Space (W.links + W.auxiliary) :=
    fun y => W.system.equation (Fin.append p y) with hf
  set Ofb : Set (Space (2 * W.links + W.auxiliary)) :=
    {y | Fin.append p y ∈ M.system.domain} with hOfb
  have hOfbopen : IsOpen Ofb := M.system.domain_open.preimage (continuous_append_right p)
  have hfib : ∀ y, y ∈ M.system.fiber p ↔ y ∈ Ofb ∧ f y = 0 := by
    intro y
    simp only [OpenSystem.fiber, OpenSystem.zeros, Set.mem_ofPred_eq, hOfb, hf, M.equation]
  have hfan : AnalyticOnNhd ℝ f Ofb := by
    intro y hy
    have h := M.system.equation_analytic _ hy
    rw [M.equation] at h
    exact h.comp (analyticAt_append_right p y)
  have hxO : x ∈ Ofb := ((hfib x).mp hx).1
  have hfx : f x = 0 := ((hfib x).mp hx).2
  have hsurj : Function.Surjective (fderiv ℝ f x) := by
    have h := M.row_regular.2 p x hx
    simp only [M.equation] at h
    exact h
  set f' := fderiv ℝ f x with hf'
  obtain ⟨π, ψ, r, hr, hπ, hψ0, -, -, hN⟩ :=
    analytic_level_chart hOfbopen hfan hxO f' hf'.symm hsurj
  -- the sliding family of representations
  set eσ : Space W.links → Space (2 * W.links) :=
    fun s => endpointVector W.links (fun j => R.curve (R.time j.castSucc + s j)) with heσ
  set σ : Space W.links → Space (2 * W.links + W.auxiliary) :=
    fun s => Fin.append (eσ s) (W.graph.branch (Fin.append p (eσ s))) with hσ
  have heσ0 : eσ 0 = e₀ := by
    rw [← endpointVector_wordEndpoint e₀]
    simp only [heσ, Pi.zero_apply, add_zero]
    congr 1
    funext j
    exact (WordRepresentation.endpoint_eq R j).symm
  have hσ0 : σ 0 = x := by
    simp only [hσ, heσ0]
    rw [← hv₀b, hxe]
  have hcurve := IsSolution.contDiff_one R.solution
  have heσd : ContDiff ℝ 1 eσ := by
    rw [contDiff_pi]
    intro i
    simp only [heσ, endpointVector]
    split_ifs
    · exact (contDiff_fst.comp hcurve).comp (contDiff_const.add (contDiff_apply ℝ ℝ _))
    · exact (contDiff_snd.comp hcurve).comp (contDiff_const.add (contDiff_apply ℝ ℝ _))
  have hbranchd : ContDiffAt ℝ 1 (fun s => W.graph.branch (Fin.append p (eσ s))) 0 := by
    have hb : AnalyticAt ℝ W.graph.branch (Fin.append p (eσ 0)) := by
      rw [heσ0]; exact W.graph.branch_analytic _ hbase
    exact hb.contDiffAt.comp 0 ((analyticAt_append_right p (eσ 0)).contDiffAt.comp 0
      heσd.contDiffAt)
  have hσd : ContDiffAt ℝ 1 σ 0 := by
    have h := ((appendLeftCLM (2 * W.links) W.auxiliary).contDiff.contDiffAt.comp 0
      heσd.contDiffAt).add
      ((appendRightCLM (2 * W.links) W.auxiliary).contDiff.contDiffAt.comp 0 hbranchd)
    convert h using 1
    funext s
    simp only [hσ, Function.comp_apply, appendLeftCLM_apply, appendRightCLM_apply]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  set Dσ := fderiv ℝ σ 0 with hDσ
  have hσs : HasStrictFDerivAt σ Dσ 0 := hσd.hasStrictFDerivAt (by norm_num)
  set Deσ := fderiv ℝ eσ 0 with hDeσ
  have heσfd : HasFDerivAt eσ Deσ 0 :=
    (heσd.differentiable (by norm_num) 0).hasFDerivAt
  have hDeσform : ∀ δ j, wordEndpoint (Deσ δ) j =
      δ j • V.toFun (R.curve (R.time j.castSucc)) := by
    intro δ j
    have h1 : HasFDerivAt (fun s => wordEndpoint (eσ s) j)
        ((wordEndpointCLM W.links j).comp Deσ) 0 :=
      (wordEndpointCLM W.links j).hasFDerivAt.comp 0 heσfd
    have h2 : HasFDerivAt (fun s : Space W.links => R.curve (R.time j.castSucc + s j))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (V.toFun (R.curve (R.time j.castSucc)))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin W.links => ℝ) j)) 0 := by
      have hc : HasDerivAt R.curve (V.toFun (R.curve (R.time j.castSucc)))
          (R.time j.castSucc + (0 : Space W.links) j) := by
        simpa using R.solution (R.time j.castSucc)
      exact hc.hasFDerivAt.comp 0
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin W.links => ℝ) j).hasFDerivAt.const_add
          (R.time j.castSucc))
    have heq : (fun s => wordEndpoint (eσ s) j) = fun s : Space W.links =>
        R.curve (R.time j.castSucc + s j) := by
      funext s
      simp [heσ]
    rw [heq] at h1
    have := congrArg (fun L => L δ) (h1.unique h2)
    simpa using this
  -- the endpoint block of the sliding family
  let eOf : Space (2 * W.links + W.auxiliary) →L[ℝ] Space (2 * W.links) :=
    ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * W.links + W.auxiliary) => ℝ)
        (Fin.castAdd W.auxiliary i)
  have heOfσ : ∀ s, eOf (σ s) = eσ s := by
    intro s; funext i; simp [eOf, hσ]
  have hDσinj : Function.Injective Dσ := by
    have hcomp : eOf.comp Dσ = Deσ := by
      have h1 := eOf.hasFDerivAt.comp 0 hσs.hasFDerivAt
      have h2 : (⇑eOf ∘ σ) = eσ := funext heOfσ
      rw [h2] at h1
      exact h1.unique heσfd
    rw [injective_iff_map_eq_zero]
    intro δ hδ'
    funext j
    have h := hDeσform δ j
    rw [← hcomp, ContinuousLinearMap.comp_apply, hδ', map_zero] at h
    have hz : δ j • V.toFun (R.curve (R.time j.castSucc)) = 0 := by
      rw [← h]; rfl
    rcases smul_eq_zero.mp hz with h0 | h0
    · exact h0
    · exact absurd h0 (solution_field_ne_zero R.solution R.nonconstant _)
  -- the sliding family stays in the fiber
  have hσc : ContinuousAt σ 0 := hσs.hasFDerivAt.continuousAt
  have heσc : ContinuousAt eσ 0 := heσfd.continuousAt
  have hbaseev : ∀ᶠ s in 𝓝 (0 : Space W.links), Fin.append p (eσ s) ∈ W.graph.base :=
    ((continuous_append_right p).continuousAt.comp heσc).eventually_mem
      (by simp only [Function.comp_apply, heσ0]; exact W.graph.base_open.mem_nhds hbase)
  have hdomev : ∀ᶠ s in 𝓝 (0 : Space W.links), σ s ∈ Ofb :=
    hσc.eventually_mem (by rw [hσ0]; exact hOfbopen.mem_nhds hxO)
  have hrowev : ∀ᶠ s in 𝓝 (0 : Space W.links), ∀ j, reducedRows W p (eσ s) j = 0 := by
    rw [Filter.eventually_all]
    intro j
    set T := R.terminal j
    set a := R.time j.castSucc
    set b := R.time j.succ
    have hslide := link_mismatch_sliding R.solution
      (R.time_increasing (Fin.castSucc_lt_succ (i := j))) T.flow T.duration T.follows
    have hzc := Hilbert16.Flows.IsSolution.continuous R.solution
    have hXc : Continuous fun q : ℝ × ℝ => endpointPair (R.curve (a + q.1)) (R.curve (b + q.2)) := by
      have h1 : Continuous fun q : ℝ × ℝ => R.curve (a + q.1) :=
        hzc.comp (continuous_const.add continuous_fst)
      have h2 : Continuous fun q : ℝ × ℝ => R.curve (b + q.2) :=
        hzc.comp (continuous_const.add continuous_snd)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst.comp h1
      · exact continuous_snd.comp h1
      · exact continuous_fst.comp h2
      · exact continuous_snd.comp h2
    have htied : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
        endpointPair (R.curve (a + q.1)) (R.curve (b + q.2)) ∈ T.tied.room :=
      hXc.continuousAt.eventually_mem (by
        simp only [add_zero]; exact T.tied.room_open.mem_nhds T.tied.contains)
    have htend : Tendsto (fun s : Space W.links => (s j, s (cyclicNext j))) (𝓝 0) (𝓝 (0, 0)) :=
      ((continuous_apply j).prodMk (continuous_apply (cyclicNext j))).tendsto' _ _ (by simp)
    filter_upwards [htend.eventually (hslide.and htied)] with s hs
    obtain ⟨⟨-, hm⟩, ht⟩ := hs
    have hpair : wordEndpointPair (eσ s) j =
        endpointPair (R.curve (a + s j)) (R.curve (b + s (cyclicNext j))) := by
      simp only [wordEndpointPair, heσ, wordEndpoint_endpointVector]
      rw [WordRepresentation.curve_next R]
    simp only [reducedRows, hp, W.parameter_identity V j, hpair]
    rw [T.tied.identity _ ht, hm, mul_zero]
  have hfibev : ∀ᶠ s in 𝓝 (0 : Space W.links), σ s ∈ M.system.fiber p ∧ W.firstPoint (σ s) ∈ C := by
    filter_upwards [hbaseev, hdomev, hrowev] with s hb hd hrow
    refine ⟨(hfib _).mpr ⟨hd, ?_⟩, ?_⟩
    · have hWd : Fin.append p (σ s) ∈ W.system.domain := ((M.domain _).mp hd).1
      simp only [hf, hσ]
      rw [equation_on_graph W p (eσ s) hb hWd]
      have : reducedRows W p (eσ s) = 0 := funext hrow
      rw [this]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    · have hend : W.endpoints (σ s) = eσ s := by
        funext i; simp [WordMatchingSystem.endpoints, hσ]
      simp only [WordMatchingSystem.firstPoint, hend, heσ, wordEndpoint_endpointVector]
      exact (Set.ext_iff.mp R.image _).mpr ⟨_, rfl⟩
  -- the kernel has the dimension of the sliding family
  have hker_dim : Module.finrank ℝ f'.ker = W.links := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (f' : Space (2 * W.links + W.auxiliary) →ₗ[ℝ] Space (W.links + W.auxiliary))
    have hr' : LinearMap.range
        (f' : Space (2 * W.links + W.auxiliary) →ₗ[ℝ] Space (W.links + W.auxiliary)) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    rw [hr', finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    change Module.finrank ℝ (LinearMap.ker
      (f' : Space (2 * W.links + W.auxiliary) →ₗ[ℝ] Space (W.links + W.auxiliary))) = W.links
    omega
  have hfd : HasFDerivAt f f' x := (hfan x hxO).differentiableAt.hasFDerivAt
  have hkerσ : ∀ δ, f' (Dσ δ) = 0 := by
    have h1 : HasFDerivAt (f ∘ σ) (f'.comp Dσ) 0 := by
      have hfd' : HasFDerivAt f f' (σ 0) := by rw [hσ0]; exact hfd
      exact hfd'.comp 0 hσs.hasFDerivAt
    have h2 : (f ∘ σ) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hfibev] with s hs
      exact ((hfib _).mp hs.1).2
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const _ _)
    intro δ
    have := congrArg (fun L => L δ) h3
    simpa using this
  -- the kernel coordinate of the sliding family is a local homeomorphism
  let L : Space W.links →L[ℝ] f'.ker := π.comp Dσ
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    have hmem : Dσ δ ∈ f'.ker := hkerσ δ
    have h1 : π (Dσ δ) = ⟨Dσ δ, hmem⟩ := hπ ⟨Dσ δ, hmem⟩
    have h2 : (⟨Dσ δ, hmem⟩ : f'.ker) = 0 := by rw [← h1]; exact hδ
    apply hDσinj
    rw [map_zero]
    exact congrArg Subtype.val h2
  have hLsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : Space W.links →ₗ[ℝ] f'.ker))
      (by rw [Module.finrank_fin_fun, hker_dim])).mp hLinj
  set τ : Space W.links → f'.ker := fun s => π (σ s - x) with hτ
  have hτs : HasStrictFDerivAt τ L 0 :=
    π.hasStrictFDerivAt.comp 0 (hσs.sub_const x)
  have hτ0 : τ 0 = 0 := by simp [hτ, hσ0]
  have hmap := hτs.map_nhds_eq_of_surj
    ((LinearMap.range_eq_top (f := (L : Space W.links →ₗ[ℝ] f'.ker))).mpr hLsurj)
  rw [hτ0] at hmap
  -- assembly
  obtain ⟨N₁, hN₁open, hxN₁, hN₁⟩ := hN r hr
  have hS0 : {s | (σ s ∈ M.system.fiber p ∧ W.firstPoint (σ s) ∈ C) ∧ σ s ∈ N₁} ∈
      𝓝 (0 : Space W.links) :=
    hfibev.and (hσc.eventually_mem (by rw [hσ0]; exact hN₁open.mem_nhds hxN₁))
  have himg : τ '' {s | (σ s ∈ M.system.fiber p ∧ W.firstPoint (σ s) ∈ C) ∧ σ s ∈ N₁} ∈
      𝓝 (0 : f'.ker) := by
    rw [← hmap]; exact Filter.image_mem_map hS0
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨N₂, hN₂open, hxN₂, hN₂⟩ := hN ρ hρ
  refine ⟨N₁ ∩ N₂, hN₁open.inter hN₂open, ⟨hxN₁, hxN₂⟩, ?_⟩
  intro y ⟨hy₁, hy₂⟩ hyF
  obtain ⟨hyO, hfy⟩ := (hfib y).mp hyF
  have hfy' : f y = f x := by rw [hfy, hfx]
  obtain ⟨hball, hψy⟩ := hN₂ y hy₂ hyO hfy'
  obtain ⟨s, ⟨⟨hsF, hsC⟩, hsN⟩, hτs'⟩ := hρball hball
  obtain ⟨hsO, hfs⟩ := (hfib (σ s)).mp hsF
  have hfs' : f (σ s) = f x := by rw [hfs, hfx]
  have hψs := (hN₁ (σ s) hsN hsO hfs').2
  have hψy' := (hN₁ y hy₁ hyO hfy').2
  have hys : y = σ s := by
    rw [← hψy', ← hψs]
    congr 1
    exact hτs'.symm
  rw [hys]
  exact hsC

end Hilbert16.MatchingSystems
