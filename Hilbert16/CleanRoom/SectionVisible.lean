import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawInvariant
import Hilbert16.CleanRoom.RawMove
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionPull
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # The zero section with a visible cutoff

The restriction of a list to the ordinary zero section keeps every old raw expression, both
lateral germs, the backgrounds and the logarithms. The cutoff functions are not part of the
restriction: smooth changes of cutoff are made locally in the retained variables. Here every
cutoff of the restricted scalar is one auxiliary rule `1/2 + arctan (Re x₀) / π` in the first
retained coordinate. Its first real derivative never vanishes, so its region is its whole
domain, and every source of the old scalar keeps its support on the section.
Source: `04-calculus.tex:95–122,185–241,1089–1105`; `05-elimination.tex:723–748`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OrdinaryProducers

section Rule

/-- The auxiliary rule in the first independent coordinate, and one half without coordinates. -/
def visibleRule (N : ℕ) (x : ComplexSpace N) : ℂ :=
  if h : 0 < N then ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ)

theorem visibleRule_of_pos {N : ℕ} (h : 0 < N) (x : ComplexSpace N) :
    visibleRule N x = ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) := by
  simp only [visibleRule, h, dite_true]

theorem contDiff_visibleRule (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (visibleRule N) := by
  by_cases h : 0 < N
  · have same : visibleRule N = fun x : ComplexSpace N =>
        ((1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi : ℝ) : ℂ) := funext (visibleRule_of_pos h)
    rw [same]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace N => (x ⟨0, h⟩).re :=
      Complex.reCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) ⟨0, h⟩
        |>.restrictScalars ℝ).contDiff
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : ComplexSpace N => 1 / 2 + Real.arctan (x ⟨0, h⟩).re / Real.pi :=
      contDiff_const.add ((Real.contDiff_arctan.comp h1).div_const _)
    exact Complex.ofRealCLM.contDiff.comp h2
  · have same : visibleRule N = fun _ : ComplexSpace N => ((1 / 2 : ℝ) : ℂ) := by
      funext x
      simp only [visibleRule, h, dite_false]
    rw [same]
    exact contDiff_const

/-- The rule is real and lies between zero and one. -/
theorem visibleRule_mem (N : ℕ) (x : ComplexSpace N) :
    (visibleRule N x).im = 0 ∧ 0 ≤ (visibleRule N x).re ∧ (visibleRule N x).re ≤ 1 := by
  by_cases h : 0 < N
  · rw [visibleRule_of_pos h]
    have lower := Real.neg_pi_div_two_lt_arctan (x ⟨0, h⟩).re
    have upper := Real.arctan_lt_pi_div_two (x ⟨0, h⟩).re
    have pi := Real.pi_pos
    have below : -(1 / 2 : ℝ) < Real.arctan (x ⟨0, h⟩).re / Real.pi := by
      rw [lt_div_iff₀ pi]
      linarith
    have above : Real.arctan (x ⟨0, h⟩).re / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ pi]
      linarith
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_re]
      linarith
  · simp only [visibleRule, h, dite_false, Complex.ofReal_im, Complex.ofReal_re]
    norm_num

/-- The first real derivative of the rule never vanishes. -/
theorem visibleRule_jet_ne {N : ℕ} (h : 0 < N) (x : ComplexSpace N) :
    complexIndependentJet [(⟨0, h⟩, false)] (visibleRule N) x ≠ 0 := by
  have same : visibleRule N = fun y : ComplexSpace N =>
      Complex.ofReal (1 / 2 + Real.arctan (y ⟨0, h⟩).re / Real.pi) := funext (visibleRule_of_pos h)
  change fderiv ℝ (visibleRule N) x (Pi.single ⟨0, h⟩ (1 : ℂ)) ≠ 0
  let L : ComplexSpace N →L[ℝ] ℝ := Complex.reCLM.comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) ⟨0, h⟩).restrictScalars ℝ)
  have inner : HasFDerivAt (fun y : ComplexSpace N => (y ⟨0, h⟩).re) L x := L.hasFDerivAt
  have outer : HasDerivAt (fun r : ℝ => 1 / 2 + Real.arctan r / Real.pi)
      ((1 / (1 + (x ⟨0, h⟩).re ^ 2)) / Real.pi) (x ⟨0, h⟩).re := by
    convert ((Real.hasDerivAt_arctan (x ⟨0, h⟩).re).div_const Real.pi).const_add (1 / 2) using 1 <;>
      ring
  have real := outer.comp_hasFDerivAt x inner
  have complex := Complex.ofRealCLM.hasFDerivAt.comp x real
  have deriv : fderiv ℝ (visibleRule N) x =
      Complex.ofRealCLM.comp (((1 / (1 + (x ⟨0, h⟩).re ^ 2)) / Real.pi) • L) := by
    rw [same]
    exact complex.fderiv
  have value : (Complex.ofRealCLM.comp
      (((1 / (1 + (x ⟨0, h⟩).re ^ 2)) / Real.pi) • L)) (Pi.single ⟨0, h⟩ (1 : ℂ)) =
      (((1 / (1 + (x ⟨0, h⟩).re ^ 2)) / Real.pi : ℝ) : ℂ) := by
    simp [L]
  rw [deriv, value]
  exact Complex.ofReal_ne_zero.mpr
    (div_ne_zero (div_ne_zero one_ne_zero (by positivity)) Real.pi_ne_zero)

/-- The visible cutoff: one representative for every determination, all with the rule on the
whole space. -/
def visibleCutoff (Tag : Type) (N : ℕ) : LiftedFunction Tag N where
  Representative := Tag
  tag := id
  domain _ := univ
  domain_open _ := isOpen_univ
  value _ := visibleRule N
  smooth _ := (contDiff_visibleRule N).contDiffOn
  overlap _ _ _ := fun _ _ => rfl

end Rule

section Core

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-- The zero section of a core with the visible cutoff. Everything else is the pullback.
Source: `04-calculus.tex:95–122,1089–1105`; `05-elimination.tex:723–748`. -/
def sectionCore (C : PacketCore Tag F (n + 1) 0) : PacketCore Tag F n 0 :=
  { pullbackCore C with
    cutoff := fun _ => visibleCutoff Tag (n + k)
    cutoff_real := fun _ _ x _ => visibleRule_mem (n + k) x }

theorem sectionCore_realDomain (C : PacketCore Tag F (n + 1) 0) :
    (sectionCore C).realDomain = sectionInputMap (n := n) (k := k) ⁻¹' C.realDomain := rfl

theorem sectionCore_tree (C : PacketCore Tag F (n + 1) 0) :
    (sectionCore C).tree = (pullbackCore C).tree := rfl

/-- The cutoff region of the visible cutoff is the whole domain of its evaluation. -/
theorem visibleCutoff_jet {R : PacketRequest m n k 0} {T : PacketTest F n 0 R}
    (C : PacketCore Tag F (n + 1) 0) (E : PacketEvaluation (sectionCore C) T) (c : (sectionCore C).Cutoff)
    (h : 0 < n + k) {z : ℂ} (hz : z ∈ E.cutoffDomain c) :
    (E.cutoff c).jet [(⟨0, h⟩, false)] z ≠ 0 := by
  obtain ⟨W, r, _, hzW, _, hrep⟩ := (E.cutoff c).locally_represented z hz
  rw [(hrep z ⟨hzW, hz⟩).2 [(⟨0, h⟩, false)]]
  exact visibleRule_jet_ne h _

/-- A member of a frame restricted to the zero section with the visible cutoff. -/
def sectionFrameAtom {C : PacketCore Tag F (n + 1) 0} (Y : FrameAtom C) : FrameAtom (sectionCore C) where
  core := sectionCore Y.core
  backgroundAtlas_frame := congrArg (fun g l => pullbackAtlas (g l)) Y.backgroundAtlas_frame
  background_frame := congrArg (fun g sign j l => (g sign j l).linearPullback (complexZeroSection n k))
    Y.background_frame
  logarithm_frame := congrArg (fun g sign j l => (g sign j l).linearPullback (complexZeroSection n k))
    Y.logarithm_frame
  realLift_frame := congrArg (fun g x => g (sectionInputMap (n := n) (k := k) x)) Y.realLift_frame
  freeDomain_frame := Y.freeDomain_frame

end Core

/-- The zero section with the visible cutoff keeps the joint law of a frame, with its common plan
chosen before the family. Source: `04-calculus.tex:95–122,223–241,1089–1105`;
`05-elimination.tex:723–748`. -/
def SectionJointLaw : Prop :=
  ∀ {Tag : Type} {m n k t : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}
    (Y : Fin t → FrameAtom C) (context : Fin t),
    JointGrowth.JointLaw C Y → JointGrowth.JointLaw (sectionCore C) (fun e => sectionFrameAtom (Y e))

/-- The selected members keep their indices on the zero section. -/
theorem sectionListed_of_joint (law : SectionJointLaw) {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0} {X : Fin (s + 1) → PacketCore Tag F (n + 1) 0}
    (old : JointGrowth.Listed C X) :
    JointGrowth.Listed (sectionCore C) (fun i => sectionCore (X i)) := by
  obtain ⟨t, Y, index, same, room, joint⟩ := old
  exact ⟨t, fun e => sectionFrameAtom (Y e), index, fun e => congrArg sectionCore (same e),
    fun e => Set.preimage_mono (room e), law Y (index 0) joint⟩

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) 0} {B : PacketRegimeWitness (Y 0).core}

/-- The zero section with the visible cutoff restricts every old scalar. -/
theorem Move.section_pull_visible (P : RealPacketField Tag F (n + 1) 0) :
    Stage.Pull (Move.section n).ordinary ((Move.section n).input k)
      ((Move.section n).complexInput k) P (sectionCore P.core) :=
  Move.section_pull P

variable {T : Type} {M K l : ℕ} {G : FlagSignature M K} {c : Space l}
  {P : RealPacketField T G l c} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem RawStack.sectionVisible_domain (H : RawStack source Y B) (i : Fin (d + 1)) :
    (sectionCore (Y i).core).realDomain = (sectionCore (Y 0).core).realDomain :=
  H.section_domain i

theorem RawStack.sectionVisible_compatible (H : RawStack source Y B) :
    Compatible (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core) := by
  intro i
  have compat := H.ready.2.2.1 i
  refine ⟨?_, ?_, ?_, ?_, (H.sectionVisible_domain i).subset,
    fun R => ⟨R, R.refines_refl, fun X => Eventually.of_forall fun j => ?_⟩⟩
  · exact congrArg (fun g => fun j => pullbackAtlas (g j)) compat.backgroundAtlas
  · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k))
      compat.background
  · exact congrArg (fun g => fun s j l => (g s j l).linearPullback (complexZeroSection n k))
      compat.logarithm
  · exact congrArg (fun g => g ∘ sectionInputMap (n := n) (k := k)) compat.lift
  · exact (H.sectionVisible_domain i).symm ▸ X.point_admissible j

/-- The zero section of a raw stack from the record of the restricted list with the visible
cutoff. Source: `04-calculus.tex:185–241,1068–1105`; `05-elimination.tex:723–748`. -/
theorem RawStack.section_of_visible (H : RawStack source Y B)
    (record : JointGrowth.Recorded (sectionCore (Y 0).core) (fun i => sectionCore (Y i).core)) :
    (Move.section n).RawPull Y :=
  ⟨fun i => sectionCore (Y i).core, H.sectionVisible_compatible, H.sectionVisible_domain,
    pullbackTree_positive H.ready.2.1, record, fun i => Move.section_pull_visible (Y i)⟩

#print axioms contDiff_visibleRule
#print axioms visibleRule_mem
#print axioms visibleRule_jet_ne
#print axioms sectionCore
#print axioms visibleCutoff_jet
#print axioms Move.section_pull_visible
#print axioms RawStack.section_of_visible
#print axioms sectionFrameAtom
#print axioms sectionListed_of_joint

end Hilbert16.CleanRoom
