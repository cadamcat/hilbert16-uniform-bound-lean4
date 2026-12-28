import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceCoreGoal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Actual independent evaluations on the affine source chart -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The independent input is continuous wherever both original source
functions are defined. Source: 04-calculus.tex:95–127. -/
theorem PacketTest.input_continuousOn {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    ContinuousOn T.input (T.ordinary.domain ∩ T.path.domain) := by
  have ho := T.ordinary.holomorphic.continuousOn.mono (inter_subset_left :
    T.ordinary.domain ∩ T.path.domain ⊆ T.ordinary.domain)
  have hf := T.path.freeLog_analytic.continuousOn.mono (inter_subset_right :
    T.ordinary.domain ∩ T.path.domain ⊆ T.path.domain)
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [PacketTest.input, Fin.append_left, Function.comp_def] using
      (continuous_apply i).comp_continuousOn ho
  · intro i
    simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using
      Complex.continuous_exp.comp_continuousOn ((continuous_apply i).comp_continuousOn hf)

/-- The selected affine raw functions cover every room before any comparison.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–158. -/
theorem affineSourceEvaluation_covered
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) {R : PacketRequest 1 1 1 (0 : Space 1)}
    (T : PacketTest singleFreeSignature 1 (0 : Space 1) R)
    (background_geometry : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = 0)
    (phase : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      -Real.pi < (T.path.freeLog z 0).im ∧ (T.path.freeLog z 0).im < Real.pi) :
    ∃ E : PacketEvaluation C T, E.coverageThreshold = ⟨[]⟩ := by
  let sourceDomain := T.ordinary.domain ∩ T.path.domain
  have openSource : IsOpen sourceDomain := T.ordinary.domain_open.inter T.path.domain_open
  have bandSource : ∀ sign j, (T.geometry.room sign j).domain ⊆ sourceDomain := by
    intro sign j z hz
    exact ⟨(T.room_ordinary_range hz).1, T.geometry.path_domain sign j hz⟩
  have bg_coverage : ∀ l sign α x,
      Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw sign α) () x) := by
    intro l sign α x
    change Nonempty (RepresentativeAt ((C.backgroundAtlas l).asLaterTail.raw sign α) () x)
    rw [background_zero l]
    exact ⟨⟨(), by trivial, rfl⟩⟩
  have bg_value : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (C.background sign j l) () (T.input z),
        r.value = (T.geometry.determination sign j).background z l := by
    intro sign j l z hz r
    rw [background_geometry sign j l z hz]
    change (C.background sign j l).value r.representative (T.input z) = 0
    have h := C.background_raw_identity sign j l
    revert r
    rw [h]
    change ∀ r : RepresentativeAt ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩)
      () (T.input z), ((C.backgroundAtlas l).asLaterTail.raw sign ⟨j.castSucc, 0⟩).value
        r.representative (T.input z) = 0
    rw [background_zero l]
    intro r
    rfl
  have log_coverage : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () (T.input z)) := by
    intro sign j l z hz
    apply logarithm_coverage
    change Complex.exp (T.path.freeLog z 0) ∈ Complex.slitPlane
    exact Complex.expOpenPartialHomeomorph.map_source (phase sign j z hz)
  have log_value : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      ∀ r : RepresentativeAt (C.logarithm sign j l) () (T.input z),
        r.value = (T.geometry.determination sign j).logarithm l z := by
    intro sign j l z hz r
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    change (C.logarithm sign j 0).value r.representative (T.input z) = _
    rw [logarithm_value _ _ _ _ _ r.contains]
    change Complex.log (Complex.exp (T.path.freeLog z 0)) = _
    rw [Complex.log_exp (phase sign j z hz).1 (phase sign j z hz).2.le]
    have h := (T.geometry.determination sign j).free_identity z
      (T.geometry.domain_inside sign j hz) (0 : Fin 1)
    exact h.symm
  have regionSource : ∀ u : PacketDomainUse 1,
      (match u.region with
        | .band => (T.geometry.room u.sign u.owner).domain
        | .collar => (T.geometry.room u.sign u.owner).collar
        | .fringe => (T.geometry.room u.sign u.owner).fringe) ⊆ sourceDomain := by
    intro u z hz
    apply bandSource u.sign u.owner
    cases h : u.region with
    | band => simpa only [h] using hz
    | collar => exact (show z ∈ (T.geometry.room u.sign u.owner).collar by simpa only [h] using hz).1
    | fringe => exact (show z ∈ (T.geometry.room u.sign u.owner).fringe by simpa only [h] using hz).1
  let E := packetEvaluationOfSourceCoverage (C := C) (T := T)
    (fun _ _ => sourceDomain) (fun _ _ => openSource) (fun _ _ => T.input_continuousOn)
    (fun _ _ => ()) rfl (fun sign α z _ => raw_coverage sign α (T.input z))
    (fun sign j _ _ => bandSource sign j)
    (fun _ _ _ => sourceDomain) (fun _ _ _ => openSource) (fun _ _ _ => T.input_continuousOn)
    (fun l sign α z _ => bg_coverage l sign α (T.input z)) (fun _ sign j => bandSource sign j)
    (fun sign j => T.input_continuousOn.mono (bandSource sign j)) bg_value log_coverage log_value
    (by intro u hu; cases u.backgroundNode <;> exact regionSource u)
    (fun _ => ∅) (fun _ => isOpen_empty) (fun _ => continuousOn_empty T.input)
    (fun _ => ()) (fun c => (nocutoffs.false c).elim)
  exact ⟨E.val, rfl⟩

/-- The original global raw functions and principal logarithm construct
packet evaluations on every admitted affine test. Neither an evaluation
nor a trial germ or source-capability record is a premise.
Source: 04-calculus.tex:95–158,663–674,795–855. -/
theorem affineSourceEvaluation
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) {R : PacketRequest 1 1 1 (0 : Space 1)}
    (T : PacketTest singleFreeSignature 1 (0 : Space 1) R)
    (background_geometry : ∀ sign j l z, z ∈ (T.geometry.room sign j).domain →
      (T.geometry.determination sign j).background z l = 0)
    (phase : ∀ sign j z, z ∈ (T.geometry.room sign j).domain →
      -Real.pi < (T.path.freeLog z 0).im ∧ (T.path.freeLog z 0).im < Real.pi) :
    Nonempty (PacketEvaluation C T) := by
  obtain ⟨E, _⟩ := affineSourceEvaluation_covered C raw_coverage background_zero
    logarithm_coverage logarithm_value nocutoffs T background_geometry phase
  exact ⟨E⟩

#print axioms PacketTest.input_continuousOn
#print axioms affineSourceEvaluation

end Hilbert16.Blueprint
