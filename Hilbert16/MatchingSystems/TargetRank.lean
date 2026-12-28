import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.TargetRegular
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.MatchingSystems.Hyperbolicity
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.MatchingSystems.WordGeometry
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.PolynomialVariation
/-!
# Full row rank of matching words at hyperbolic targets

At a target representation the auxiliary graph equations contribute an invertible block in the
auxiliary unknowns. Eliminating that block leaves the link rows, which are nonzero multiples of
actual flow mismatches. Their differential is the cyclic transverse matrix, invertible because
the return multiplier of a hyperbolic orbit differs from one.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- The link rows after substituting the auxiliary graph. -/
def reducedRows (W : WordMatchingSystem) (p : Space W.parameters)
    (e : Space (2 * W.links)) : Space W.links := fun j =>
  (W.letter j).presentation.physicalMismatch
    (Fin.append (W.parameterBlock j p) (wordEndpointPair e j))

/-- The reduced link rows have surjective differential at a hyperbolic target. -/
theorem reducedRows_hasFDerivAt_surjective {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (hC : IsHyperbolicOrbit V C)
    (R : WordRepresentation W V C x) :
    ∃ R' : Space (2 * W.links) →L[ℝ] Space W.links,
      HasFDerivAt (reducedRows W (W.parameter V)) R' (W.endpoints x) ∧
        Function.Surjective R' := by
  set p := W.parameter V with hp
  set e₀ := W.endpoints x with he₀
  have hlink : ∀ j : Fin W.links, ∃ L : Space (2 * W.links) →L[ℝ] ℝ,
      HasFDerivAt (fun e => reducedRows W p e j) L e₀ ∧
      ∀ δ, L δ * determinant (V.toFun (R.curve (R.time j.succ)))
          (stateDirection (R.terminal j).flow.horizontalClock) =
        (R.terminal j).tied.factor (wordEndpointPair e₀ j) *
          (determinant (V.toFun (wordEndpoint e₀ (cyclicNext j))) (wordEndpoint δ (cyclicNext j)) -
            Real.exp (∫ t in R.time j.castSucc..R.time j.succ, divergence V (R.curve t)) *
              determinant (V.toFun (wordEndpoint e₀ j)) (wordEndpoint δ j)) := by
    intro j
    have hpair : wordEndpointPair e₀ j =
        endpointPair (R.curve (R.time j.castSucc)) (R.curve (R.time j.succ)) :=
      WordRepresentation.pair_eq R j
    obtain ⟨hMd, hM0, -, hformula⟩ := link_mismatch_derivative R.solution
      (R.time_increasing (Fin.castSucc_lt_succ (i := j))) (by simp) (by simp)
      (R.terminal j).flow (R.terminal j).duration (R.terminal j).follows
    have hroom : wordEndpointPair e₀ j ∈ (R.terminal j).tied.room := by
      rw [hpair]; exact (R.terminal j).tied.contains
    have hfac : HasFDerivAt (R.terminal j).tied.factor
        (fderiv ℝ (R.terminal j).tied.factor (wordEndpointPair e₀ j)) (wordEndpointPair e₀ j) :=
      ((R.terminal j).tied.factor_analytic _ hroom).differentiableAt.hasFDerivAt
    have hmis : HasFDerivAt (R.terminal j).flow.mismatch
        (fderiv ℝ (R.terminal j).flow.mismatch
          (endpointPair (R.curve (R.time j.castSucc)) (R.curve (R.time j.succ))))
        (wordEndpointPair e₀ j) := by
      rw [hpair]; exact hMd.hasFDerivAt
    have hprod := (hfac.comp e₀ (hasFDerivAt_wordEndpointPair j e₀)).mul
      (hmis.comp e₀ (hasFDerivAt_wordEndpointPair j e₀))
    refine ⟨_, hprod.congr_of_eventuallyEq ?_, ?_⟩
    · have hc : ContinuousAt (fun e : Space (2 * W.links) => wordEndpointPair e j) e₀ :=
        (hasFDerivAt_wordEndpointPair j e₀).continuousAt
      filter_upwards [hc.eventually_mem ((R.terminal j).tied.room_open.mem_nhds hroom)] with e he
      simp only [reducedRows, hp, W.parameter_identity V j]
      exact (R.terminal j).tied.identity _ he
    · intro δ
      have hM0' : (R.terminal j).flow.mismatch (wordEndpointPair e₀ j) = 0 := by
        rw [hpair]; exact hM0
      have hf := hformula (wordEndpointPair δ j)
      simp only [leftEndpoint_wordEndpointPair, rightEndpoint_wordEndpointPair] at hf
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, Function.comp_apply, hM0', zero_smul, add_zero,
        smul_eq_mul, wordPairCLM_apply]
      rw [mul_assoc, hf, WordRepresentation.next_endpoint_eq R, WordRepresentation.endpoint_eq R]
  choose L hLd hL using hlink
  refine ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.mpr hLd, ?_⟩
  apply cyclic_rows_surjective (ContinuousLinearMap.pi L)
    (fun j => V.toFun (wordEndpoint e₀ j))
    (fun j => by rw [WordRepresentation.endpoint_eq R]; exact solution_field_ne_zero R.solution R.nonconstant _)
    (fun j => Real.exp (∫ t in R.time j.castSucc..R.time j.succ, divergence V (R.curve t)))
    (fun j => (R.terminal j).tied.factor (wordEndpointPair e₀ j))
    (fun j => determinant (V.toFun (R.curve (R.time j.succ)))
      (stateDirection (R.terminal j).flow.horizontalClock))
  · rw [← Real.exp_sum, WordRepresentation.sum_link_integrals R]
    exact multiplier_ne_one_of_simple hC R.solution R.period_positive R.periodic R.image R.simple
  · intro j
    apply (R.terminal j).tied.factor_nonzero
    rw [WordRepresentation.pair_eq R j]
    exact (R.terminal j).tied.contains
  · intro j
    exact (link_mismatch_derivative R.solution (R.time_increasing (Fin.castSucc_lt_succ (i := j)))
      (by simp) (by simp) (R.terminal j).flow (R.terminal j).duration
      (R.terminal j).follows).2.2.1
  · intro δ j
    exact hL j δ

/-- Every target representation of a hyperbolic orbit has full row rank. -/
theorem word_target_regular {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (hC : IsHyperbolicOrbit V C)
    (R : WordRepresentation W V C x) :
    Function.Surjective
      (fderiv ℝ (fun y => W.system.equation (Fin.append (W.parameter V) y)) x) := by
  set p := W.parameter V with hp
  set e₀ := W.endpoints x with he₀
  set v₀ : Space W.auxiliary := fun i => x (Fin.natAdd (2 * W.links) i) with hv₀
  have hx : Fin.append e₀ v₀ = x := Fin.append_castAdd_natAdd
  have hdom : Fin.append p x ∈ W.system.domain := R.zero.1
  have hzero : W.system.equation (Fin.append p x) = 0 := R.zero.2
  have hdom' : Fin.append p (Fin.append e₀ v₀) ∈ W.system.domain := by rw [hx]; exact hdom
  have hbase : Fin.append p e₀ ∈ W.graph.base := R.graph_base
  have hamb : Fin.append (Fin.append p e₀) v₀ ∈ W.graph.ambient := W.domain_graph p e₀ v₀ hdom'
  have hG0 : W.graph.equation (Fin.append (Fin.append p e₀) v₀) = 0 := by
    have h := W.equations p e₀ v₀ hdom'
    rw [hx, hzero] at h
    funext i
    have := congrFun h (Fin.natAdd W.links i)
    simpa using this.symm
  have hv₀b : v₀ = W.graph.branch (Fin.append p e₀) := W.graph.unique _ hbase v₀ hamb hG0
  -- the differential of the full system
  set F : Space (2 * W.links + W.auxiliary) → Space (W.links + W.auxiliary) :=
    fun y => W.system.equation (Fin.append p y) with hF
  have hFan : AnalyticAt ℝ F x :=
    (W.system.equation_analytic _ hdom).comp (analyticAt_append_right p x)
  set D := fderiv ℝ F x with hD
  have hFd : HasFDerivAt F D x := hFan.differentiableAt.hasFDerivAt
  have hdomev : ∀ᶠ y in 𝓝 x, Fin.append p y ∈ W.system.domain :=
    (continuous_append_right p).continuousAt.eventually_mem (W.system.domain_open.mem_nhds hdom)
  -- the auxiliary block
  set B := fderiv ℝ (fun w => W.graph.equation (Fin.append (Fin.append p e₀) w)) v₀ with hB
  have hBbij : Function.Bijective B := by
    have := W.graph.regular _ hbase
    rwa [← hv₀b] at this
  have hDB : ∀ w, (fun i => D (Fin.append 0 w) (Fin.natAdd W.links i)) = B w := by
    let πG : Space (W.links + W.auxiliary) →L[ℝ] Space W.auxiliary :=
      ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (W.links + W.auxiliary) => ℝ)
          (Fin.natAdd W.links i)
    have hFd' : HasFDerivAt F D (Fin.append e₀ v₀) := by rw [hx]; exact hFd
    have hFψ : HasFDerivAt (fun w => πG (F (Fin.append e₀ w)))
        (πG.comp (D.comp (appendRightCLM (2 * W.links) W.auxiliary))) v₀ :=
      πG.hasFDerivAt.comp v₀ (hFd'.comp v₀ (hasFDerivAt_append_right e₀ v₀))
    have hGan : AnalyticAt ℝ (fun w => W.graph.equation (Fin.append (Fin.append p e₀) w)) v₀ :=
      (W.graph.equation_analytic _ hamb).comp (analyticAt_append_right _ v₀)
    have hev : (fun w => πG (F (Fin.append e₀ w))) =ᶠ[𝓝 v₀]
        fun w => W.graph.equation (Fin.append (Fin.append p e₀) w) := by
      have hc : ContinuousAt (fun w : Space W.auxiliary => Fin.append p (Fin.append e₀ w)) v₀ :=
        ((continuous_append_right p).comp (continuous_append_right e₀)).continuousAt
      filter_upwards [hc.eventually_mem (W.system.domain_open.mem_nhds hdom')] with w hw
      funext i
      simp [πG, hF, W.equations p e₀ w hw]
    have huniq := (hFψ.congr_of_eventuallyEq hev.symm).unique hGan.differentiableAt.hasFDerivAt
    intro w
    have := congrArg (fun L => L w) huniq
    simpa [πG] using this
  -- the graph map and the reduced rows
  obtain ⟨R', hR'd, hR'⟩ := reducedRows_hasFDerivAt_surjective hC R
  have hbranch : AnalyticAt ℝ (fun u => W.graph.branch (Fin.append p u)) e₀ :=
    (W.graph.branch_analytic _ hbase).comp (analyticAt_append_right p e₀)
  set b' := fderiv ℝ (fun u => W.graph.branch (Fin.append p u)) e₀ with hb'
  set Φ' := (appendLeftCLM (2 * W.links) W.auxiliary).comp (ContinuousLinearMap.id ℝ _) +
    (appendRightCLM (2 * W.links) W.auxiliary).comp b' with hΦ'
  have hΦd : HasFDerivAt (fun u => Fin.append u (W.graph.branch (Fin.append p u))) Φ' e₀ :=
    hasFDerivAt_append (hasFDerivAt_id e₀) hbranch.differentiableAt.hasFDerivAt
  have hDΦ : ∀ u, D (Φ' u) = Fin.append (R' u) 0 := by
    have hΦx : Fin.append e₀ (W.graph.branch (Fin.append p e₀)) = x := by rw [← hv₀b, hx]
    have hFd' : HasFDerivAt F D (Fin.append e₀ (W.graph.branch (Fin.append p e₀))) := by
      rw [hΦx]; exact hFd
    have hcomp := hFd'.comp e₀ hΦd
    have happ : HasFDerivAt (fun u => Fin.append (reducedRows W p u) (0 : Space W.auxiliary))
        ((appendLeftCLM W.links W.auxiliary).comp R') e₀ :=
      (appendLeftCLM W.links W.auxiliary).hasFDerivAt.comp e₀ hR'd
    have hev : (F ∘ fun u => Fin.append u (W.graph.branch (Fin.append p u))) =ᶠ[𝓝 e₀]
        fun u => Fin.append (reducedRows W p u) 0 := by
      have hbaseev : ∀ᶠ u in 𝓝 e₀, Fin.append p u ∈ W.graph.base :=
        (continuous_append_right p).continuousAt.eventually_mem (W.graph.base_open.mem_nhds hbase)
      have hdomev2 : ∀ᶠ u in 𝓝 e₀,
          Fin.append p (Fin.append u (W.graph.branch (Fin.append p u))) ∈ W.system.domain := by
        have hc : ContinuousAt
            (fun u => Fin.append p (Fin.append u (W.graph.branch (Fin.append p u)))) e₀ :=
          (continuous_append_right p).continuousAt.comp hΦd.continuousAt
        exact hc.eventually_mem (W.system.domain_open.mem_nhds (by rw [hΦx]; exact hdom))
      filter_upwards [hbaseev, hdomev2] with u hu hdu
      simp only [Function.comp_apply, hF]
      rw [W.equations p u _ hdu, (W.graph.tied _ hu).2]
      congr 1
      funext j
      rw [W.output_identity p u hu j, W.argument_identity p u hu j]
      exact ((W.letter j).presentation.tied_identity _ (W.base_admissible p u hu j)).symm
    have huniq := (hcomp.congr_of_eventuallyEq hev.symm).unique happ
    intro u
    have := congrArg (fun L => L u) huniq
    simpa using this
  exact surjective_of_graph_elimination D B hBbij.2 hDB Φ' R' hR' hDΦ

end Hilbert16.MatchingSystems

/-- The cyclic transverse matrix is invertible when the return multiplier differs from one;
auxiliary graph equations contribute an invertible block.
Source: 11-counting.tex:447–503. -/
theorem Hilbert16.Blueprint.Packages.matching_target_rank_proof {d : ℕ}
    (A : Hilbert16.Blueprint.OpenWordAtlas d) : A.TargetRegular := by
  intro V _ j C x hC R
  exact Hilbert16.MatchingSystems.word_target_regular hC R

#print axioms Hilbert16.Blueprint.Packages.matching_target_rank_proof
