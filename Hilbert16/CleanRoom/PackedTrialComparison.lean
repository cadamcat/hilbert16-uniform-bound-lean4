import Mathlib.Analysis.Calculus.ContDiff.Basic
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialEquation
import Hilbert16.CleanRoom.TrialProjection
/-! # The common equations in packed independent trial coordinates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.CommonInputs

open ContinuousLinearMap Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U W : Endpoint source} {extra l l' q d d' : ℕ} (p : CommonInputs U W extra)

/-- The projection reads the retained ordinary coordinates and the same free
coordinates. Source lines `05-elimination.tex:241–245,319–332`. -/
def projectLinear : Space (W.n + W.k) →L[ℝ] Space (U.n + U.k) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun j => ContinuousLinearMap.proj (Fin.castAdd W.k (p.ordinary j)))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd W.n (Fin.cast p.free.symm j))))

theorem projectLinear_apply (x : Space (W.n + W.k)) : p.projectLinear x = p.project x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [projectLinear, project, ContinuousLinearMap.pi_apply]

theorem projectLinear_norm : ‖p.projectLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [projectLinear_apply, one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [project, Fin.append_left]
    exact norm_le_pi_norm x _
  · rw [project, Fin.append_right]
    exact norm_le_pi_norm x _

/-- Use the same projection between the two packed independent inputs. -/
def packedProject (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    Space ((l' + W.k) + q) →L[ℝ] Space ((l + U.k) + q) :=
  (U.trialPackedInputs oldSize).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (p.projectLinear ∘L (W.trialPackedInputs newSize).toContinuousLinearEquiv.toContinuousLinearMap)

theorem packedProject_apply (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (z : Space ((l' + W.k) + q)) :
    p.packedProject oldSize newSize z = (U.trialPackedInputs oldSize).symm (p.project (W.trialPackedInputs newSize z)) := by
  change (U.trialPackedInputs oldSize).symm (p.projectLinear (W.trialPackedInputs newSize z)) = _
  rw [projectLinear_apply]

/-- Packing preserves the bound of the full retained-input projection,
including the unknown derivatives. Source lines `05-elimination.tex:495–506,547–567`. -/
theorem packedProject_norm (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    ‖p.packedProject oldSize newSize‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  change ‖(U.trialPackedInputs oldSize).symm (p.projectLinear (W.trialPackedInputs newSize x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, one_mul]
  calc
    _ ≤ ‖p.projectLinear‖ * ‖W.trialPackedInputs newSize x‖ := le_opNorm _ _
    _ ≤ ‖x‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) p.projectLinear_norm

/-- Project the retained inputs with the varied unknown omitted. -/
def packedSourceMap (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    Space (l' + W.k) →L[ℝ] Space (l + U.k) :=
  fst ℝ (Space (l + U.k)) (Space q) ∘L
    ((appendCoordinates (l + U.k) q).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (p.packedProject oldSize newSize ∘L
        ((appendCoordinates (l' + W.k) q).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          inl ℝ (Space (l' + W.k)) (Space q))))

theorem packedSourceMap_apply (oldSize : U.n = l + q) (newSize : W.n = l' + q) (x : Space (l' + W.k)) :
    p.packedSourceMap oldSize newSize x =
      U.retainedTrialValues oldSize (p.project (W.trialPackedInputs newSize (Fin.append x 0))) := by
  funext j
  change p.packedProject oldSize newSize (Fin.append x 0) (Fin.castAdd q j) = _
  rw [p.packedProject_apply]
  rfl

/-- The packed projection retains the unknown component for every independent
trial input. Source lines `05-elimination.tex:319–332,425–435,528–564`. -/
theorem packedProject_append (retained : p.retains) (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (x : Space (l' + W.k)) (v : Space q) :
    p.packedProject oldSize newSize (Fin.append x v) = Fin.append (p.packedSourceMap oldSize newSize x) v := by
  have retainedAtZero : W.retainedTrialValues newSize (W.trialPackedInputs newSize (Fin.append x 0)) = x := by
    funext j
    change (W.trialPackedInputs newSize).symm (W.trialPackedInputs newSize (Fin.append x 0))
      (Fin.castAdd q j) = x j
    rw [LinearIsometryEquiv.symm_apply_apply, Fin.append_left]
  apply (U.trialPackedInputs oldSize).injective
  rw [p.packedProject_apply, LinearIsometryEquiv.apply_symm_apply, p.packedSourceMap_apply,
    U.trialPackedInputs_rebuild, ← p.project_trialPoint retained oldSize newSize,
    ← W.trialPackedInputs_rebuild, retainedAtZero]

/-- The old equation on the new trial coordinates comes from its original slots. -/
def pulledPackedEquation (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) : Space ((l' + W.k) + q) → Space q :=
  U.packedEquation oldSize indices hd ∘ p.packedProject oldSize newSize

/-- Pull back the old equation's room by the same retained input map.
Source lines `05-elimination.tex:425–435,528–550`. -/
def pulledPackedDomain (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    Set (Space ((l' + W.k) + q)) :=
  p.packedProject oldSize newSize ⁻¹' (U.trialPackedInputs oldSize ⁻¹' U.field.core.realDomain)

theorem mem_pulledPackedDomain (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (z : Space ((l' + W.k) + q)) :
    z ∈ p.pulledPackedDomain oldSize newSize ↔
      p.project (W.trialPackedInputs newSize z) ∈ U.field.core.realDomain := by
  change U.trialPackedInputs oldSize (p.packedProject oldSize newSize z) ∈ U.field.core.realDomain ↔ _
  rw [p.packedProject_apply, LinearIsometryEquiv.apply_symm_apply]

theorem pulledPackedDomain_open (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    IsOpen (p.pulledPackedDomain oldSize newSize) :=
  (U.field.core.realDomain_open.preimage (U.trialPackedInputs oldSize).continuous).preimage
    (p.packedProject oldSize newSize).continuous

theorem pulledPackedEquation_analytic (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) :
    AnalyticOnNhd ℝ (p.pulledPackedEquation oldSize newSize indices hd)
      (p.pulledPackedDomain oldSize newSize) := by
  intro z hz
  exact (U.packedEquation_analytic oldSize indices hd _ hz).comp_of_eq
    ((p.packedProject oldSize newSize).analyticAt z) rfl

/-- The retained linear projection costs no derivative power on the old room.
Source lines `05-elimination.tex:495–506,547–567`. -/
theorem pulledPackedEquation_derivative_norm (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) (j : ℕ) {z : Space ((l' + W.k) + q)}
    (hz : z ∈ p.pulledPackedDomain oldSize newSize) :
    ‖iteratedFDeriv ℝ j (p.pulledPackedEquation oldSize newSize indices hd) z‖ ≤
      ‖iteratedFDeriv ℝ j (U.packedEquation oldSize indices hd) (p.packedProject oldSize newSize z)‖ := by
  let project := p.packedProject oldSize newSize
  let room := U.trialPackedInputs oldSize ⁻¹' U.field.core.realDomain
  let equation := U.packedEquation oldSize indices hd
  have roomOpen : IsOpen room :=
    U.field.core.realDomain_open.preimage (U.trialPackedInputs oldSize).continuous
  have pullOpen : IsOpen (project ⁻¹' room) := roomOpen.preimage project.continuous
  have smooth : ContDiffOn ℝ j equation room :=
    (U.packedEquation_analytic oldSize indices hd).contDiffOn_of_completeSpace
  have inRoom : project z ∈ room := hz
  change ‖iteratedFDeriv ℝ j (equation ∘ project) z‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen j pullOpen hz,
    project.iteratedFDerivWithin_comp_right smooth roomOpen.uniqueDiffOn pullOpen.uniqueDiffOn
      inRoom (le_refl (j : ℕ∞ω)),
    iteratedFDerivWithin_of_isOpen j roomOpen inRoom]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (p.packedProject_norm oldSize newSize))

theorem pulledPackedEquation_append (retained : p.retains) (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) (x : Space (l' + W.k)) (v : Space q) :
    p.pulledPackedEquation oldSize newSize indices hd (Fin.append x v) =
      U.packedEquation oldSize indices hd (Fin.append (p.packedSourceMap oldSize newSize x) v) := by
  rw [pulledPackedEquation, Function.comp_apply, p.packedProject_append retained]

/-- Measuring the equation difference in packed coordinates preserves its
norm at every derivative order. Source lines `05-elimination.tex:425–435,547–567`. -/
theorem packed_difference_jets (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (indices : Fin q → Fin (d + 1)) (hd : d = U.d) (indices' : Fin q → Fin (d' + 1)) (hd' : d' = W.d)
    (z : Space ((l' + W.k) + q)) (order : ℕ) :
    ‖iteratedFDeriv ℝ order (fun x => W.packedEquation newSize indices' hd' x -
      p.pulledPackedEquation oldSize newSize indices hd x) z‖ =
      ‖iteratedFDeriv ℝ order (fun x => W.equations indices' hd' x - U.equations indices hd (p.project x))
        (W.trialPackedInputs newSize z)‖ := by
  let difference (x : Space (W.n + W.k)) := W.equations indices' hd' x - U.equations indices hd (p.project x)
  have exactDifference : (fun x => W.packedEquation newSize indices' hd' x -
      p.pulledPackedEquation oldSize newSize indices hd x) = difference ∘ W.trialPackedInputs newSize := by
    funext x
    change W.equations indices' hd' (W.trialPackedInputs newSize x) -
        U.equations indices hd (U.trialPackedInputs oldSize (p.packedProject oldSize newSize x)) = _
    rw [p.packedProject_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [exactDifference]
  exact (W.trialPackedInputs newSize).norm_iteratedFDeriv_comp_right difference z order

#print axioms projectLinear_apply
#print axioms projectLinear_norm
#print axioms packedProject_norm
#print axioms packedProject_append
#print axioms mem_pulledPackedDomain
#print axioms pulledPackedDomain_open
#print axioms pulledPackedEquation_analytic
#print axioms pulledPackedEquation_derivative_norm
#print axioms pulledPackedEquation_append
#print axioms packed_difference_jets

end Hilbert16.CleanRoom.CommonInputs

namespace Hilbert16.CleanRoom.StageHistory

open ContinuousLinearMap Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K l l' q d extra : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  {W : Endpoint source} (p : CommonInputs H.endpoint W extra)

/-- The selected center graph is an analytic root of the projected old
field in the new trial coordinates. The projection preserves its unknown
Jacobian, and the graph still maps into the old equation room.
Source lines `05-elimination.tex:319–332,425–435,528–550`. -/
theorem packed_center_on_lifted_inputs (retained : p.retains) (newSize : W.n = l' + q)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) :
    let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    let project := p.packedSourceMap (l := l) rfl newSize
    let root : Space (l' + W.k) → Space q := J.2.1.value ∘ project
    let field := p.pulledPackedEquation (l := l) rfl newSize idx rfl
    let domain := project ⁻¹' J.1.problem.sourceDomain
    AnalyticOnNhd ℝ root domain ∧
      ∀ x ∈ domain,
        p.project (W.trialPackedInputs newSize (Fin.append x (root x))) ∈ H.endpoint.field.core.realDomain ∧
        field (Fin.append x (root x)) = 0 ∧
        fderiv ℝ (fun v => field (Fin.append x v)) (root x) =
          (J.2.1.jacobian (project x)).toContinuousLinearMap := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let project : Space (l' + W.k) →L[ℝ] Space (l + K) := p.packedSourceMap (l := l) rfl newSize
  let root : Space (l' + W.k) → Space q := J.2.1.value ∘ project
  let field := p.pulledPackedEquation (l := l) rfl newSize idx rfl
  have center := H.packed_at_selected_regular_graph idx reg ok
  refine ⟨?_, fun x hx => ?_⟩
  · intro x hx
    exact (center.1 (project x) hx).comp_of_eq (project.analyticAt x) rfl
  · have old := center.2 (project x) hx
    have same (v : Space q) : field (Fin.append x v) =
        H.endpoint.packedEquation rfl idx rfl (Fin.append (project x) v) :=
      p.pulledPackedEquation_append retained rfl newSize idx rfl x v
    have oldSize : H.endpoint.n = l + q := rfl
    let pack := H.endpoint.trialPackedInputs oldSize
    let z := Fin.append x (root x)
    have projectedPoint : p.project (W.trialPackedInputs newSize z) =
        pack (Fin.append (project x) (root x)) := calc
      _ = pack (pack.symm (p.project (W.trialPackedInputs newSize z))) := (pack.apply_symm_apply _).symm
      _ = pack (p.packedProject oldSize newSize z) := congrArg pack (p.packedProject_apply oldSize newSize z).symm
      _ = _ := congrArg pack (p.packedProject_append retained oldSize newSize x (root x))
    have atRoot : pack (Fin.append (project x) (root x)) ∈ H.endpoint.field.core.realDomain := old.1
    have oldRoom : p.project (W.trialPackedInputs newSize z) ∈ H.endpoint.field.core.realDomain :=
      projectedPoint.symm ▸ atRoot
    refine ⟨oldRoom, (same (root x)).trans old.2.1, ?_⟩
    change fderiv ℝ (fun v => field (Fin.append x v)) (root x) = _
    rw [funext same]
    exact old.2.2

#print axioms packed_center_on_lifted_inputs

end Hilbert16.CleanRoom.StageHistory

namespace Hilbert16.CleanRoom.CommonInputs

open ContinuousLinearMap
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U W : Endpoint source} {extra l l' q : ℕ} (p : CommonInputs U W extra)

/-- The retained ordinary projection is determined by the inserted block and
its position in the finite calculation. Source lines `05-elimination.tex:319–332,495–506`. -/
theorem packedSourceMap_ordinary (retained : p.retains) (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (x : Space (l' + W.k)) (j : Fin l) :
    p.packedSourceMap oldSize newSize x (Fin.castAdd U.k j) =
      x (Fin.castAdd W.k ⟨extra + j.val, by have := p.count; omega⟩) := by
  let j' : Fin l' := ⟨extra + j.val, by have := p.count; omega⟩
  let i := Fin.cast oldSize.symm (Fin.castAdd q j)
  let w := W.trialPackedInputs newSize (Fin.append x 0)
  have placed : p.ordinary i = Fin.cast newSize.symm (Fin.castAdd q j') :=
    Fin.ext (by exact retained i)
  have recovered : U.retainedTrialValues oldSize (p.project w) (Fin.castAdd U.k j) =
      p.project w (Fin.castAdd U.k i) := by
    change (U.trialPackedInputs oldSize).symm (p.project w) (Fin.castAdd q (Fin.castAdd U.k j)) = _
    rw [← U.trialOrder_prefix oldSize j]
    exact congrFun ((U.trialPackedInputs oldSize).apply_symm_apply (p.project w)) (Fin.castAdd U.k i)
  calc
    _ = U.retainedTrialValues oldSize (p.project w) (Fin.castAdd U.k j) :=
      congrFun (p.packedSourceMap_apply oldSize newSize x) _
    _ = p.project w (Fin.castAdd U.k i) := recovered
    _ = w (Fin.castAdd W.k (p.ordinary i)) := Fin.append_left _ _ _
    _ = x (Fin.castAdd W.k j') := by
      rw [placed]
      change Fin.append x (0 : Space q) (W.trialOrder newSize (Fin.castAdd W.k
        (Fin.cast newSize.symm (Fin.castAdd q j')))) = _
      rw [W.trialOrder_prefix newSize j', Fin.append_left]

theorem packedSourceMap_free (oldSize : U.n = l + q) (newSize : W.n = l' + q)
    (x : Space (l' + W.k)) (j : Fin U.k) :
    p.packedSourceMap oldSize newSize x (Fin.natAdd l j) =
      x (Fin.natAdd l' (Fin.cast p.free.symm j)) := by
  let w := W.trialPackedInputs newSize (Fin.append x 0)
  have recovered : U.retainedTrialValues oldSize (p.project w) (Fin.natAdd l j) =
      p.project w (Fin.natAdd U.n j) := by
    change (U.trialPackedInputs oldSize).symm (p.project w) (Fin.castAdd q (Fin.natAdd l j)) = _
    rw [← U.trialOrder_free oldSize j]
    exact congrFun ((U.trialPackedInputs oldSize).apply_symm_apply (p.project w)) (Fin.natAdd U.n j)
  calc
    _ = U.retainedTrialValues oldSize (p.project w) (Fin.natAdd l j) :=
      congrFun (p.packedSourceMap_apply oldSize newSize x) _
    _ = p.project w (Fin.natAdd U.n j) := recovered
    _ = w (Fin.natAdd W.n (Fin.cast p.free.symm j)) := Fin.append_right _ _ _
    _ = _ := W.trialPackedInputs_free newSize x 0 _

/-- The exact retained parameter projection preserves the power budget
under pullback. Source lines `05-elimination.tex:495–506,547–567`. -/
theorem packedSourceMap_norm (retained : p.retains) (oldSize : U.n = l + q) (newSize : W.n = l' + q) :
    ‖p.packedSourceMap oldSize newSize‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [p.packedSourceMap_ordinary retained oldSize newSize]
    exact norm_le_pi_norm x _
  · rw [p.packedSourceMap_free oldSize newSize]
    exact norm_le_pi_norm x _

#print axioms packedSourceMap_ordinary
#print axioms packedSourceMap_free
#print axioms packedSourceMap_norm

end Hilbert16.CleanRoom.CommonInputs
