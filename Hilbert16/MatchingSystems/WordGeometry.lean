import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Matching.WordData.CyclicNext
import Hilbert16.Blueprint.Matching.WordData.Endpoints
import Hilbert16.Blueprint.Matching.WordData.WordEndpoint
import Hilbert16.Blueprint.Matching.WordData.WordEndpointPair
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.MatchingSystems.Hyperbolicity
import Hilbert16.MatchingSystems.LinkVariation
import Hilbert16.MatchingSystems.Minors
import Hilbert16.Rotation.Basic
import Hilbert16.Rotation.PolynomialVariation
/-!
# Endpoints of matching words

The physical endpoints of a word are linear coordinates of the unknowns. At a target
representation the endpoint pair of each link is the pair of actual points at the ends of its
subarc, including the closing link, by periodicity.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.Rotation Set Filter
open scoped Topology

/-- One physical endpoint as a continuous linear map of the endpoint block. -/
def wordEndpointCLM (k : ℕ) (j : Fin k) : Space (2 * k) →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k) => ℝ)
      ⟨2 * j.val, by omega⟩).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * k) => ℝ)
      ⟨2 * j.val + 1, by omega⟩)

@[simp] theorem wordEndpointCLM_apply {k : ℕ} (j : Fin k) (e : Space (2 * k)) :
    wordEndpointCLM k j e = wordEndpoint e j := rfl

/-- The endpoint pair of one link as a linear map of the endpoint block. -/
def wordPairLinear (k : ℕ) (j : Fin k) : Space (2 * k) →ₗ[ℝ] Space 4 where
  toFun e := wordEndpointPair e j
  map_add' e e' := by
    funext i
    fin_cases i <;> simp [wordEndpointPair, endpointPair, wordEndpoint]
  map_smul' c e := by
    funext i
    fin_cases i <;> simp [wordEndpointPair, endpointPair, wordEndpoint]

/-- The endpoint pair of one link as a continuous linear map. -/
def wordPairCLM (k : ℕ) (j : Fin k) : Space (2 * k) →L[ℝ] Space 4 :=
  LinearMap.toContinuousLinearMap (wordPairLinear k j)

@[simp] theorem wordPairCLM_apply {k : ℕ} (j : Fin k) (e : Space (2 * k)) :
    wordPairCLM k j e = wordEndpointPair e j := rfl

theorem hasFDerivAt_wordEndpointPair {k : ℕ} (j : Fin k) (e : Space (2 * k)) :
    HasFDerivAt (fun e : Space (2 * k) => wordEndpointPair e j) (wordPairCLM k j) e :=
  (wordPairCLM k j).hasFDerivAt

@[simp] theorem leftEndpoint_wordEndpointPair {k : ℕ} (e : Space (2 * k)) (j : Fin k) :
    leftEndpoint (wordEndpointPair e j) = wordEndpoint e j := by
  simp [wordEndpointPair]

@[simp] theorem rightEndpoint_wordEndpointPair {k : ℕ} (e : Space (2 * k)) (j : Fin k) :
    rightEndpoint (wordEndpointPair e j) = wordEndpoint e (cyclicNext j) := by
  simp [wordEndpointPair]

/-- An endpoint block with prescribed physical endpoints. -/
def endpointVector (k : ℕ) (N : Fin k → Plane) : Space (2 * k) := fun i =>
  if i.val % 2 = 0 then (N ⟨i.val / 2, by omega⟩).1 else (N ⟨i.val / 2, by omega⟩).2

@[simp] theorem wordEndpoint_endpointVector {k : ℕ} (N : Fin k → Plane) (j : Fin k) :
    wordEndpoint (endpointVector k N) j = N j := by
  have h1 : (⟨2 * j.val / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp)
  have h2 : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
  have h3 : (2 * j.val + 1) % 2 = 1 := by omega
  simp only [wordEndpoint, endpointVector, Nat.mul_mod_right, ite_true, h3]
  rw [h1, h2]
  simp

/-- At a target representation each endpoint is the actual point at the start of its link. -/
theorem WordRepresentation.endpoint_eq {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (j : Fin W.links) : wordEndpoint (W.endpoints x) j = R.curve (R.time j.castSucc) :=
  R.endpoints j

/-- The next endpoint is the actual point at the end of the link, also for the closing link. -/
theorem WordRepresentation.next_endpoint_eq {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (j : Fin W.links) :
    wordEndpoint (W.endpoints x) (cyclicNext j) = R.curve (R.time j.succ) := by
  by_cases h : j.val + 1 < W.links
  · have hn : cyclicNext j = ⟨j.val + 1, h⟩ :=
      Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt h])
    rw [hn, R.endpoints]
    congr 2
  · have hj : j.val + 1 = W.links := by omega
    have hn : cyclicNext j = ⟨0, W.nonempty⟩ := Fin.ext (by simp [cyclicNext, hj])
    rw [hn, R.endpoints]
    have h0 : (⟨0, W.nonempty⟩ : Fin W.links).castSucc = 0 := Fin.ext rfl
    have hl : j.succ = Fin.last W.links := Fin.ext (by simp [hj])
    rw [h0, hl, R.time_first, R.time_last]
    simpa using (R.periodic 0).symm

theorem WordRepresentation.pair_eq {W : WordMatchingSystem} {V : PolynomialVectorField}
    {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)} (R : WordRepresentation W V C x)
    (j : Fin W.links) :
    wordEndpointPair (W.endpoints x) j =
      endpointPair (R.curve (R.time j.castSucc)) (R.curve (R.time j.succ)) := by
  rw [wordEndpointPair, WordRepresentation.endpoint_eq R, WordRepresentation.next_endpoint_eq R]

/-- The divergence integrals of the links add up to the period integral. -/
theorem WordRepresentation.sum_link_integrals {W : WordMatchingSystem}
    {V : PolynomialVectorField} {C : Set Plane} {x : Space (2 * W.links + W.auxiliary)}
    (R : WordRepresentation W V C x) :
    ∑ j : Fin W.links, ∫ t in R.time j.castSucc..R.time j.succ, divergence V (R.curve t) =
      ∫ t in (0 : ℝ)..R.period, divergence V (R.curve t) := by
  have hcont : Continuous fun t => divergence V (R.curve t) :=
    (continuous_divergence V).comp (Hilbert16.Flows.IsSolution.continuous R.solution)
  let a : ℕ → ℝ := fun i => if h : i < W.links + 1 then R.time ⟨i, h⟩ else 0
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := fun t => divergence V (R.curve t))
    (μ := MeasureTheory.volume) (a := a) (n := W.links)
    (fun _ _ => hcont.intervalIntegrable _ _)
  have ha0 : a 0 = 0 := by simp [a, ← R.time_first]
  have han : a W.links = R.period := by
    simp only [a, Nat.lt_succ_self, dif_pos]
    rw [← R.time_last]
    rfl
  rw [ha0, han] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : a j.val = R.time j.castSucc := by
    simp only [a, dif_pos (Nat.lt_succ_of_lt j.isLt)]
    rfl
  have h2 : a (j.val + 1) = R.time j.succ := by
    simp only [a, dif_pos (Nat.succ_lt_succ j.isLt)]
    rfl
  rw [h1, h2]

/-- A planar vector with unit oriented area against a nonzero vector. -/
theorem exists_unit_determinant {v : Plane} (hv : v ≠ 0) : ∃ n : Plane, determinant v n = 1 := by
  have hpos := determinant_quarterTurn_pos (v := v) (by intro h; apply hv; rw [h]; rfl)
  refine ⟨(determinant v (quarterTurn v))⁻¹ • quarterTurn v, ?_⟩
  rw [determinant_smul_right, inv_mul_cancel₀ hpos.ne']

/-- The cyclic transverse matrix of a word is surjective when the multiplier differs from one.
The coefficients are the nonzero row factors of the link equations. -/
theorem cyclic_rows_surjective {k : ℕ} (R' : Space (2 * k) →L[ℝ] Space k)
    (velocity : Fin k → Plane) (hvelocity : ∀ j, velocity j ≠ 0)
    (mult factor scale : Fin k → ℝ) (hmult : ∏ j, mult j ≠ 1) (hfactor : ∀ j, factor j ≠ 0)
    (hscale : ∀ j, scale j ≠ 0)
    (hrows : ∀ δ j, R' δ j * scale j = factor j *
      (determinant (velocity (cyclicNext j)) (wordEndpoint δ (cyclicNext j)) -
        mult j * determinant (velocity j) (wordEndpoint δ j))) :
    Function.Surjective R' := by
  intro r
  choose N hN using fun j => exists_unit_determinant (hvelocity j)
  obtain ⟨s, hs⟩ := cyclic_transfer_surjective mult hmult (fun j => r j * scale j / factor j)
  refine ⟨endpointVector k (fun j => s j • N j), ?_⟩
  funext j
  have h := hrows (endpointVector k (fun j => s j • N j)) j
  simp only [wordEndpoint_endpointVector, determinant_smul_right, hN, mul_one] at h
  rw [hs j] at h
  have : R' (endpointVector k fun j => s j • N j) j * scale j = r j * scale j := by
    rw [h]; field_simp [hfactor j]
  exact mul_right_cancel₀ (hscale j) this

/-- Row elimination of an invertible auxiliary graph block. -/
theorem surjective_of_graph_elimination {n₁ n₂ m₁ m₂ : ℕ}
    (D : Space (n₁ + n₂) →L[ℝ] Space (m₁ + m₂)) (B : Space n₂ →L[ℝ] Space m₂)
    (hB : Function.Surjective B)
    (hDB : ∀ w, (fun i => D (Fin.append 0 w) (Fin.natAdd m₁ i)) = B w)
    (Φ' : Space n₁ →L[ℝ] Space (n₁ + n₂)) (R' : Space n₁ →L[ℝ] Space m₁)
    (hR : Function.Surjective R') (hDΦ : ∀ u, D (Φ' u) = Fin.append (R' u) 0) :
    Function.Surjective D := by
  intro y
  obtain ⟨w, hw⟩ := hB (fun i => y (Fin.natAdd m₁ i))
  set c : Space m₁ := fun i => D (Fin.append 0 w) (Fin.castAdd m₂ i) with hc
  obtain ⟨u, hu⟩ := hR (fun i => y (Fin.castAdd m₂ i) - c i)
  refine ⟨Φ' u + Fin.append 0 w, ?_⟩
  rw [map_add, hDΦ, hu]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [c]
  · have := congrFun (hDB w) i
    simp only [Pi.add_apply, Fin.append_right, Pi.zero_apply, zero_add]
    rw [this, hw]

/-- Inclusion of the left block of a concatenated coordinate space. -/
def appendLeftCLM (a n : ℕ) : Space a →L[ℝ] Space (a + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.append y 0
      map_add' := fun y y' => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }

/-- Inclusion of the right block of a concatenated coordinate space. -/
def appendRightCLM (a n : ℕ) : Space n →L[ℝ] Space (a + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.append 0 y
      map_add' := fun y y' => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
      map_smul' := fun c y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp }

@[simp] theorem appendLeftCLM_apply {a n : ℕ} (y : Space a) :
    appendLeftCLM a n y = Fin.append y 0 := rfl

@[simp] theorem appendRightCLM_apply {a n : ℕ} (y : Space n) :
    appendRightCLM a n y = Fin.append 0 y := rfl

theorem append_eq_add {a n : ℕ} (p : Space a) (y : Space n) :
    Fin.append p y = Fin.append p 0 + Fin.append 0 y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem hasFDerivAt_append_right {a n : ℕ} (p : Space a) (y : Space n) :
    HasFDerivAt (fun y : Space n => Fin.append p y) (appendRightCLM a n) y := by
  have h := ((appendRightCLM a n).hasFDerivAt (x := y)).const_add (Fin.append p 0)
  convert h using 1
  funext y
  rw [append_eq_add]
  rfl

theorem analyticAt_append_right {a n : ℕ} (p : Space a) (y : Space n) :
    AnalyticAt ℝ (fun y : Space n => Fin.append p y) y := by
  have h := ((appendRightCLM a n).analyticAt y).add (analyticAt_const (v := Fin.append p 0))
  convert h using 1
  funext y
  simp only [Pi.add_apply, appendRightCLM_apply]
  rw [append_eq_add]
  exact add_comm _ _

theorem continuous_append_right {a n : ℕ} (p : Space a) :
    Continuous fun y : Space n => Fin.append p y :=
  continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_append_right p y).continuousAt

theorem hasFDerivAt_append {a n : ℕ} {f : Space a → Space a} {g : Space a → Space n}
    {f' : Space a →L[ℝ] Space a} {g' : Space a →L[ℝ] Space n} {u : Space a}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) :
    HasFDerivAt (fun u => Fin.append (f u) (g u))
      ((appendLeftCLM a n).comp f' + (appendRightCLM a n).comp g') u := by
  have h := ((appendLeftCLM a n).hasFDerivAt.comp u hf).add
    ((appendRightCLM a n).hasFDerivAt.comp u hg)
  convert h using 1
  funext u
  change Fin.append (f u) (g u) = Fin.append (f u) 0 + Fin.append 0 (g u)
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

end Hilbert16.MatchingSystems
