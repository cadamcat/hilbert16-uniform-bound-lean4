import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.UsesCatalog
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.GeometricTemplates
import Hilbert16.Blueprint.Subdivision.Templates.GeometricWordRepresentation
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Assembly
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.MatchingSystems.Atlas
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.MatchingSystems.LocalTarget
import Hilbert16.MatchingSystems.MinorCharts
import Hilbert16.MatchingSystems.WordGeometry
import Hilbert16.MatchingWords.Compilation
/-!
# Matching word atlas from letter systems

This module compiles literal letter systems from a terminal catalog into a full
open word atlas satisfying `OpenWordAtlas.UsesCatalog`.
-/

noncomputable section

namespace Hilbert16.MatchingWords

open Hilbert16.Blueprint Hilbert16.MatchingSystems Set Filter
open scoped Topology Classical

theorem not_periodic_connector {V : PolynomialVectorField} {curve : ℝ → Plane}
    {period : ℝ} (hT : 0 < period) (hz : IsSolution V curve)
    (hper : Function.Periodic curve period) (horizontal forward : Bool)
    (hor : ∀ t ∈ Set.Icc 0 period, 0 < (if forward then (1 : ℝ) else -1) * physicalClock horizontal (V.toFun (curve t))) :
    False := by
  let s : ℝ := if forward then 1 else -1
  let f : ℝ → ℝ := fun t => s * physicalClock horizontal (curve t)
  have hfderiv (t : ℝ) : HasDerivAt f (s * physicalClock horizontal (V.toFun (curve t))) t := by
    have := (clockFunctional horizontal).hasFDerivAt.comp_hasDerivAt t (hz t)
    simpa [clockFunctional_apply] using this.const_mul s
  have hfcont : ContinuousOn f (Set.Icc 0 period) :=
    fun t _ => (hfderiv t).continuousAt.continuousWithinAt
  have hfmono : StrictMonoOn f (Set.Icc 0 period) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 period) hfcont
    intro t ht
    have ht' : t ∈ Set.Icc 0 period := interior_subset ht
    rw [(hfderiv t).deriv]
    exact hor t ht'
  have hpos : f 0 < f period := hfmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  have heq : f period = f 0 := by
    dsimp [f]
    have hper0 : curve period = curve 0 := by simpa using hper 0
    rw [hper0]
  rw [heq] at hpos
  exact lt_irrefl _ hpos

theorem not_periodic_interior {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) {V : PolynomialVectorField} (hV : V.DegreeLE d)
    {curve : ℝ → Plane} {period : ℝ} (hT : 0 < period) (hz : IsSolution V curve)
    (hper : Function.Periodic curve period) (forward : Bool)
    (had : ∀ t ∈ Set.Icc 0 period, Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ P.region)
    (hor : ∀ t ∈ Set.Icc 0 period, 0 < (if forward then (1 : ℝ) else -1) *
      P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))) :
    False := by
  let s : ℝ := if forward then 1 else -1
  let p := A.parameter V
  have hrec : A.field p = V := A.recovery V hV
  let coord1 : Plane → ℝ := fun z => (P.coordinate (Fin.append p (planeCoordinates z))).1
  have han : AnalyticOnNhd ℝ coord1 {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp_analyticOnNhd (P.coordinate_analytic p))
  let f : ℝ → ℝ := fun t => s * coord1 (curve t)
  have hfderiv (t : ℝ) (ht : t ∈ Set.Icc 0 period) : HasDerivAt f (s * P.clockVelocity (Fin.append p (planeCoordinates (curve t)))) t := by
    have h1 : HasDerivAt curve (V.toFun (curve t)) t := hz t
    have hmem : curve t ∈ {z | Fin.append p (planeCoordinates z) ∈ P.region} := had t ht
    have hd1 : HasFDerivAt coord1 (fderiv ℝ coord1 (curve t)) (curve t) :=
      (han (curve t) hmem).differentiableAt.hasFDerivAt
    have hcomp := hd1.comp_hasDerivAt t h1
    have hvel := P.clock_velocity p (curve t) (had t ht)
    rw [← hrec] at hcomp
    rw [← hvel] at hcomp
    exact hcomp.const_mul s
  have hfcont : ContinuousOn f (Set.Icc 0 period) := by
    intro t ht
    exact (hfderiv t ht).continuousAt.continuousWithinAt
  have hfmono : StrictMonoOn f (Set.Icc 0 period) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 period) hfcont
    intro t ht
    have ht' : t ∈ Set.Icc 0 period := interior_subset ht
    rw [(hfderiv t ht').deriv]
    exact hor t ht'
  have hpos : f 0 < f period := hfmono ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT
  have heq : f period = f 0 := by
    dsimp [f]
    have hper0 : curve period = curve 0 := by simpa using hper 0
    rw [hper0]
  rw [heq] at hpos
  exact lt_irrefl _ hpos

theorem length_ge_two_of_geometricWordRepresentation {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} {V : PolynomialVectorField} {C : Set Plane}
    {w : List (GeometricLetter S.count)} (R : GeometricWordRepresentation S V C w) :
    2 ≤ w.length := by
  by_contra hlt
  have hlen : w.length = 1 := by
    have := R.nonempty
    omega
  have hT := R.period_positive
  have h0 : (0 : Fin (w.length + 1)) = ⟨0, by omega⟩ := rfl
  have h1 : Fin.last w.length = ⟨1, by omega⟩ := Fin.ext (by simp [hlen])
  have ht0 : R.time ⟨0, by omega⟩ = 0 := by
    have := R.time_first; rwa [h0] at this
  have ht1 : R.time ⟨1, by omega⟩ = R.period := by
    have := R.time_last; rwa [h1] at this
  have hj : (⟨0, by omega⟩ : Fin w.length).castSucc = ⟨0, by omega⟩ := rfl
  have hj' : (⟨0, by omega⟩ : Fin w.length).succ = ⟨1, by omega⟩ := rfl
  have had := R.admissible ⟨0, by omega⟩
  have hor := R.orientation ⟨0, by omega⟩
  rw [hj, hj', ht0, ht1] at had hor
  cases heq : w.get ⟨0, by omega⟩ with
  | connector horizontal forward =>
      rw [heq] at hor
      exact not_periodic_connector hT R.solution R.periodic horizontal forward hor
  | interior i forward =>
      rw [heq] at had hor
      exact not_periodic_interior (S.piece i) R.degree hT R.solution R.periodic forward had hor

theorem wordEndpoint_endpointVector_cyclicNext (k : ℕ) (hk : 2 ≤ k)
    (curve : ℝ → Plane) (period : ℝ) (hper : Function.Periodic curve period)
    (time : Fin (k + 1) → ℝ) (hfirst : time 0 = 0) (hlast : time (Fin.last k) = period)
    (j : Fin k) :
    wordEndpoint (endpointVector k (fun i => curve (time i.castSucc))) (cyclicNext j) =
      curve (time j.succ) := by
  rw [wordEndpoint_endpointVector]
  by_cases h : j.val + 1 < k
  · have hn : cyclicNext j = ⟨j.val + 1, h⟩ := Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt h])
    rw [hn]
    congr 2
  · have hj : j.val + 1 = k := by
      have : j.val < k := j.isLt
      omega
    have hn : cyclicNext j = ⟨0, by omega⟩ := Fin.ext (by simp [cyclicNext, hj])
    rw [hn]
    have h0 : (⟨0, by omega⟩ : Fin k).castSucc = 0 := Fin.ext rfl
    have hl : j.succ = Fin.last k := Fin.ext (by simp [hj])
    rw [h0, hl, hfirst, hlast]
    simpa using (hper 0).symm

theorem wordEndpointPair_endpointVector_curve (k : ℕ) (hk : 2 ≤ k)
    (curve : ℝ → Plane) (period : ℝ) (hper : Function.Periodic curve period)
    (time : Fin (k + 1) → ℝ) (hfirst : time 0 = 0) (hlast : time (Fin.last k) = period)
    (j : Fin k) :
    wordEndpointPair (endpointVector k (fun i => curve (time i.castSucc))) j =
      endpointPair (curve (time j.castSucc)) (curve (time j.succ)) := by
  simp only [wordEndpointPair, wordEndpoint_endpointVector,
    wordEndpoint_endpointVector_cyclicNext k hk curve period hper time hfirst hlast j]

theorem isPeriodicOrbit_of_isHyperbolicOrbit {V : PolynomialVectorField} {C : Set Plane}
    (hC : IsHyperbolicOrbit V C) : IsPeriodicOrbit V C := by
  rcases hC with ⟨z, T, hz, hT, hper, hnc, hrange, -⟩
  exact ⟨z, T, hz, hT, hper, hnc, hrange⟩

theorem terminalSubarc_mismatch_zero {L : TerminalLetter} {V : PolynomialVectorField}
    {curve : ℝ → Plane} {start finish : ℝ} (h : start ≤ finish)
    (S : TerminalSubarc L V curve start finish) :
    S.flow.mismatch (endpointPair (curve start) (curve finish)) = 0 := by
  dsimp [EndpointFlowGerm.mismatch]
  have hdur := S.duration
  have hmem : finish - start ∈ Set.Icc (0 : ℝ) (finish - start) := ⟨by linarith, le_rfl⟩
  have hfol := S.follows (finish - start) hmem
  have hmid : start + (finish - start) = finish := by ring
  rw [hmid] at hfol
  rw [hdur, hfol]
  change physicalClock (!S.flow.horizontalClock) (curve finish) -
    physicalClock (!S.flow.horizontalClock) (curve finish) = 0
  exact sub_self _

theorem wordRepresentation_of_letterWordData (k : ℕ) (WD : LetterWordData k) (hk : 2 ≤ k)
    {V : PolynomialVectorField} {C_orbit : Set Plane}
    (curve : ℝ → Plane) (period : ℝ) (hT : 0 < period)
    (hz : IsSolution V curve) (hper : Function.Periodic curve period)
    (hnc : ∃ s t, curve s ≠ curve t) (himg : C_orbit = Set.range curve)
    (hsim : Set.InjOn curve (Set.Ico 0 period))
    (time : Fin (k + 1) → ℝ) (ht0 : time 0 = 0) (ht1 : time (Fin.last k) = period)
    (htmono : StrictMono time)
    (hterm : ∀ j : Fin k, Nonempty (TerminalSubarc (WD.letter j) V curve (time j.castSucc) (time j.succ))) :
    ∃ x : Space (2 * k + WD.auxiliary),
      Nonempty (WordRepresentation (WD.compileWordMatchingSystem hk) V C_orbit x) := by
  let e : Space (2 * k) := endpointVector k (fun i => curve (time i.castSucc))
  let p : Space WD.parameters := WD.parameter V
  let v : Space WD.auxiliary := WD.wordGraph.branch (Fin.append p e)
  let x : Space (2 * k + WD.auxiliary) := Fin.append e v
  have hend : (WD.compileWordMatchingSystem hk).endpoints x = e := by
    change (fun j : Fin (2 * k) => (Fin.append e v) (Fin.castAdd WD.auxiliary j)) = e
    ext i
    exact Fin.append_left e v i
  have hpe : Fin.append p e ∈ WD.wordGraph.base := by
    intro j
    have hepair : wordEndpointPair e j =
        endpointPair (curve (time j.castSucc)) (curve (time j.succ)) :=
      wordEndpointPair_endpointVector_curve k hk curve period hper time ht0 ht1 j
    have hinput := WD.graphInputCLM_apply_append j p e
    rw [hinput]
    have hparam : WD.parameterBlockCLM j p = (WD.letter j).parameter V :=
      WD.parameterBlock_parameter V j
    rw [hparam, hepair]
    let subarc := Classical.choice (hterm j)
    have hroom := subarc.tied.argument_room _ subarc.tied.contains
    rw [← (WD.system j).base] at hroom
    exact hroom
  have hgbase : Fin.append ((WD.compileWordMatchingSystem hk).parameter V)
      ((WD.compileWordMatchingSystem hk).endpoints x) ∈ (WD.compileWordMatchingSystem hk).graph.base := by
    rw [hend]
    exact hpe
  have hdom : Fin.append p x ∈ (WD.compileWordMatchingSystem hk).system.domain := by
    change ∀ j : Fin k, WD.sysInputCLM j (Fin.append p (Fin.append e v)) ∈ (WD.system j).system.domain
    intro j
    have hsys := WD.sysInputCLM_apply_append j p e v
    rw [hsys]
    have hbr : WD.auxBlockCLM j v =
        (WD.system j).graph.branch (WD.graphInputCLM j (Fin.append p e)) := by
      change WD.auxBlockCLM j (WD.wordGraphBranch (Fin.append p e)) = _
      exact WD.auxBlockCLM_mkAux _ j
    rw [hbr]
    have hinput := WD.graphInputCLM_apply_append j p e
    rw [hinput]
    have hpe_j := hpe j
    rw [hinput] at hpe_j
    exact (WD.system j).graph_points (WD.parameterBlockCLM j p) (wordEndpointPair e j) hpe_j
  have heq_zero : (WD.compileWordMatchingSystem hk).system.equation (Fin.append p x) = 0 := by
    change (WD.compileWordMatchingSystem hk).system.equation (Fin.append p (Fin.append e v)) = 0
    rw [(WD.compileWordMatchingSystem hk).equations p e v hdom]
    dsimp only [LetterWordData.compileWordMatchingSystem]
    ext i
    refine Fin.addCases (fun j => ?_) (fun m => ?_) i
    · simp only [Fin.append_left]
      change WD.wordGraph.branch (Fin.append p e) (WD.outputSlot j) -
        (WD.letter j).presentation.kernel.transfer (fun l => WD.wordGraph.branch (Fin.append p e) (WD.argumentSlot j l)) = 0
      have hout := WD.output_identity p e hpe j
      have harg := WD.argument_identity p e hpe j
      rw [hout, harg]
      have hadm := WD.base_admissible p e hpe j
      rw [← (WD.letter j).presentation.tied_identity _ hadm]
      have hparam : WD.parameterBlockCLM j p = (WD.letter j).parameter V :=
        WD.parameterBlock_parameter V j
      have hepair : wordEndpointPair e j =
          endpointPair (curve (time j.castSucc)) (curve (time j.succ)) :=
        wordEndpointPair_endpointVector_curve k hk curve period hper time ht0 ht1 j
      rw [hparam, hepair]
      let subarc := Classical.choice (hterm j)
      have hident := subarc.tied.identity _ subarc.tied.contains
      have hmis : subarc.flow.mismatch (endpointPair (curve (time j.castSucc)) (curve (time j.succ))) = 0 :=
        terminalSubarc_mismatch_zero (htmono (Fin.castSucc_lt_succ (i := j))).le subarc
      rw [hident, hmis, mul_zero]
    · simp only [Fin.append_right]
      have htied := (WD.wordGraph.tied (Fin.append p e) hpe).2
      exact congrFun htied m
  have hzero : x ∈ (WD.compileWordMatchingSystem hk).system.fiber
      ((WD.compileWordMatchingSystem hk).parameter V) := ⟨hdom, heq_zero⟩
  have hepoints (j : Fin (WD.compileWordMatchingSystem hk).links) :
      wordEndpoint ((WD.compileWordMatchingSystem hk).endpoints x) j = curve (time j.castSucc) := by
    rw [hend]
    exact wordEndpoint_endpointVector (fun i => curve (time i.castSucc)) j
  refine ⟨x, ⟨{
    zero := hzero
    graph_base := hgbase
    curve := curve
    period := period
    period_positive := hT
    solution := hz
    periodic := hper
    nonconstant := hnc
    image := himg
    simple := hsim
    time := time
    time_first := ht0
    time_last := ht1
    time_increasing := htmono
    endpoints := hepoints
    terminal := fun j => Classical.choice (hterm j)
  }⟩⟩

abbrev PreCatalogWord {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T) :=
  (w : T.words) × (Fin w.1.length → Fin C.count)

abbrev CatalogWord {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T) : Type :=
  { p : PreCatalogWord T C // (∀ j, C.geometric (p.2 j) = p.1.1.get j) ∧ 2 ≤ p.1.1.length }

def catalogWordData {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation)
    (cw : CatalogWord T C) : LetterWordData cw.1.1.1.length where
  letter := fun j => C.letter (cw.1.2 j)
  system := fun j => systems (cw.1.2 j)

def catalogWordMatchingSystem {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation)
    (cw : CatalogWord T C) : WordMatchingSystem :=
  (catalogWordData T C systems cw).compileWordMatchingSystem cw.2.2

def openWordAtlasFromLetterSystems (d : ℕ) {a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation) :
    OpenWordAtlas d where
  count := Fintype.card (CatalogWord T C)
  word := fun j =>
    catalogWordMatchingSystem T C systems ((Fintype.equivFin (CatalogWord T C)).symm j)
  exceptionBound := T.exceptionBound
  exceptions := T.exceptions
  exception_count := T.exception_count
  complete := by
    intro V hV C_orbit hC hsq hnotexc
    have hper : IsPeriodicOrbit V C_orbit := isPeriodicOrbit_of_isHyperbolicOrbit hC
    obtain ⟨w, hw, R, chosen, hgeom, hterm⟩ := C.complete V hV C_orbit hper hsq hnotexc
    have hlen : 2 ≤ w.length := length_ge_two_of_geometricWordRepresentation R
    let cw : CatalogWord T C := ⟨⟨⟨w, hw⟩, chosen⟩, ⟨hgeom, hlen⟩⟩
    obtain ⟨x, hx⟩ := wordRepresentation_of_letterWordData w.length (catalogWordData T C systems cw) hlen
      R.curve R.period R.period_positive R.solution R.periodic R.nonconstant R.image R.simple
      R.time R.time_first R.time_last R.time_increasing hterm
    refine ⟨Fintype.equivFin (CatalogWord T C) cw, ?_⟩
    rw [(Fintype.equivFin (CatalogWord T C)).symm_apply_apply cw]
    exact ⟨x, hx⟩

theorem openWordAtlas_usesCatalog {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation) :
    (openWordAtlasFromLetterSystems d T C systems).UsesCatalog T C := by
  dsimp [openWordAtlasFromLetterSystems, OpenWordAtlas.UsesCatalog]
  refine ⟨rfl, rfl, ?_⟩
  intro j
  dsimp [catalogWordMatchingSystem, LetterWordData.compileWordMatchingSystem, catalogWordData]
  let cw := (Fintype.equivFin (CatalogWord T C)).symm j
  refine ⟨cw.1.2, fun edge => rfl, ?_⟩
  have heq : (fun edge => C.geometric (cw.1.2 edge)) = cw.1.1.1.get := funext cw.2.1
  have heq2 : List.ofFn (fun edge => C.geometric (cw.1.2 edge)) = List.ofFn cw.1.1.1.get :=
    congrArg List.ofFn heq
  rw [heq2, List.ofFn_get]
  exact cw.1.1.2

end Hilbert16.MatchingWords

namespace Hilbert16.Blueprint.Packages

open Hilbert16.MatchingWords

theorem matching_from_letter_systems_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    {S : ScalarCover A} (T : GeometricTemplates S) (C : TerminalCatalog T)
    (systems : ∀ j, TerminalLetterSystem (C.letter j).presentation) :
    ∃ W : OpenWordAtlas d, W.UsesCatalog T C :=
  ⟨openWordAtlasFromLetterSystems d T C systems, openWordAtlas_usesCatalog T C systems⟩

#print axioms matching_from_letter_systems_proof

end Hilbert16.Blueprint.Packages
