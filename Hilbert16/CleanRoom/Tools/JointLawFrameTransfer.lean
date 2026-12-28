import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Cast
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.CastValue
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
/-! # Targets, regimes and determinations of two scalars on one frame

Two scalars of one frame have the same backgrounds, logarithms, real lifts and free domain. The selected real
points of one of them which lie in the ordinary domain of the other are selected points of the other, with the
same marks and flag. Source: `03-separation.tex:78–112,1146–1166,1288–1299`; `04-calculus.tex:90–118,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K L : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- Two scalars with literally the same retained frame. Source: `04-calculus.tex:223–241,280–313`. -/
structure SameFrame (K L : PacketCore Tag F n b) : Prop where
  background : L.background = K.background
  logarithm : L.logarithm = K.logarithm
  lift : L.realLift = K.realLift
  free : L.freeDomain = K.freeDomain

theorem SameFrame.symm (same : SameFrame K L) : SameFrame L K :=
  ⟨same.background.symm, same.logarithm.symm, same.lift.symm, same.free.symm⟩

theorem sameFrame_of_atom (Z : FrameAtom C) : SameFrame C Z.core :=
  ⟨Z.background_frame, Z.logarithm_frame, Z.realLift_frame, Z.freeDomain_frame⟩

theorem SameFrame.firstBand (_ : SameFrame K L) : L.firstBand = K.firstBand :=
  Fin.ext (L.firstBand_zero.trans K.firstBand_zero.symm)

/-- A real point of one scalar is a real point of the other once its ordinary part is. -/
theorem SameFrame.inside (same : SameFrame K L) {x : Space (n + k)} (here : x ∈ K.realDomain)
    (ordinary : (fun j => x (Fin.castAdd k j)) ∈ L.ordinaryDomain) : x ∈ L.realDomain :=
  (L.real_domain_product x).mpr ⟨ordinary, same.free ▸ ((K.real_domain_product x).mp here).2⟩

/-- Selected targets at chosen indices, read by the other scalar of the frame.
Source: `03-separation.tex:78–112,1146–1166,1288–1299`; `04-calculus.tex:90–118,223–241`. -/
def SameFrame.targets (same : SameFrame K L) (T : PacketTargets K W) (index : ℕ → ℕ) (monotone : StrictMono index)
    (inside : ∀ q, T.point (index q) ∈ L.realDomain) (box : W.ordinary.smaller ⊆ R.ordinary.smaller) :
    PacketTargets L R where
  firstBand := T.firstBand
  firstBand_zero := T.firstBand_zero
  point q := T.point (index q)
  point_admissible := inside
  lift q := T.lift (index q)
  lift_real q := (T.lift_real (index q)).trans (congrFun same.lift (T.point (index q))).symm
  central q := by
    rw [T.lift_real (index q), ← congrFun same.lift (T.point (index q))]
    exact L.realCentral _ (inside q)
  logarithm q i := (T.logarithm (index q) i).cast (congrArg (fun f => f true T.firstBand i) same.logarithm.symm)
  background q i := (T.background (index q) i).cast (congrArg (fun f => f true T.firstBand i) same.background.symm)
  logarithm_real q i := by simpa only [RepresentativeAt.cast_value] using T.logarithm_real (index q) i
  background_real q i := by simpa only [RepresentativeAt.cast_value] using T.background_real (index q) i
  ordinary_range q := box (T.ordinary_range (index q))
  flag := T.flag.reindex index monotone
  flag_saturated := T.flag_saturated.reindex index monotone
  flag_scale q i := by simpa only [FlagSequence.reindex, RepresentativeAt.cast_value] using T.flag_scale (index q) i
  flag_background q i := by
    simpa only [FlagSequence.reindex, RepresentativeAt.cast_value] using T.flag_background (index q) i

private theorem representative_value {f g : LiftedFunction Tag (n + k)} (same : g = f) {s t : Tag} (mark : t = s)
    {x : ComplexSpace (n + k)} (r : RepresentativeAt f s x) (r' : RepresentativeAt g t x) : r'.value = r.value := by
  subst same
  subst mark
  exact g.overlap r'.representative r.representative (r'.same_lift.trans r.same_lift.symm) ⟨r'.contains, r.contains⟩

/-- A real regime at chosen indices, read by the other scalar of the frame.
Source: `04-calculus.tex:197–241`; `03-separation.tex:78–112`. -/
def SameFrame.regime (same : SameFrame K L) (A : PacketRegimeWitness K) (index : ℕ → ℕ) (monotone : StrictMono index)
    (inside : ∀ q, A.point (index q) ∈ L.realDomain) : PacketRegimeWitness L where
  point q := A.point (index q)
  admissible := inside
  ordinary_converges := A.ordinary_converges.comp monotone.tendsto_atTop
  flag := A.flag.reindex index monotone
  flag_saturated := A.flag_saturated.reindex index monotone
  flag_scale q i := by
    have value := representative_value (f := K.logarithm true K.firstBand i) (g := L.logarithm true L.firstBand i)
      (by rw [same.logarithm, same.firstBand]) (congrFun same.lift (A.point (index q)))
      (K.realLogarithm _ (A.admissible (index q)) i) (L.realLogarithm _ (inside q) i)
    exact (A.flag_scale (index q) i).trans (congrArg (fun z : ℂ => Real.exp z.re) value).symm
  flag_background q i := by
    have value := representative_value (f := K.background true K.firstBand i) (g := L.background true L.firstBand i)
      (by rw [same.background, same.firstBand]) (congrFun same.lift (A.point (index q)))
      (K.realBackground _ (A.admissible (index q)) i) (L.realBackground _ (inside q) i)
    exact (A.flag_background (index q) i).trans (congrArg (fun z : ℂ => z.re) value).symm

/-- The ordinary parts of a regime converge to the germ point, so that a tail of it lies in the ordinary domain of
the other scalar. Source: `03-separation.tex:78–112`; `04-calculus.tex:46–77,223–241`. -/
theorem SameFrame.regime_tail (same : SameFrame K L) (A : PacketRegimeWitness K) :
    ∃ N : ℕ, ∀ q, A.point (q + N) ∈ L.realDomain := by
  obtain ⟨N, later⟩ := eventually_atTop.mp
    (A.ordinary_converges.eventually (L.ordinaryDomain_open.mem_nhds L.ordinary_contains))
  exact ⟨N, fun q => same.inside (A.admissible _) (later (q + N) (Nat.le_add_left _ _))⟩

/-- The regime of the other scalar. -/
theorem SameFrame.regime_exists (same : SameFrame K L) (A : PacketRegimeWitness K) : Nonempty (PacketRegimeWitness L) := by
  obtain ⟨N, inside⟩ := same.regime_tail A
  exact ⟨same.regime A (fun q => q + N) (fun _ _ lt => Nat.add_lt_add_right lt N) inside⟩

private def castEvaluation {f g : LiftedFunction Tag (n + k)} {input : ℂ → ComplexSpace (n + k)} {D : Set ℂ}
    (eq : f = g) (e : LiftedEvaluation f D input) : LiftedEvaluation g D input :=
  ⟨e.lift, e.jet, by subst eq; exact e.locally_represented⟩

/-- The retained determinations of one scalar on the test of another one of the frame. Its own cutoffs are read at
the mark of the first band. Source: `04-calculus.tex:93–122,223–241`. -/
def SameFrame.flag (same : SameFrame K L) {T : PacketTest F n b R} (e : PacketFlagEvaluation K T) :
    PacketFlagEvaluation L T where
  lift := e.lift
  root_lifts := by
    rw [same.firstBand]
    exact e.root_lifts
  background sign j i := castEvaluation (congrArg (fun f => f sign j i) same.background.symm) (e.background sign j i)
  logarithm sign j i := castEvaluation (congrArg (fun f => f sign j i) same.logarithm.symm) (e.logarithm sign j i)
  background_lift := e.background_lift
  logarithm_lift := e.logarithm_lift
  background_identity := e.background_identity
  logarithm_identity := e.logarithm_identity
  cutoffDomain c := Seed.domain (L.cutoff c) T.input (e.lift true K.firstBand)
  cutoff c := Seed.along (L.cutoff c) T.input (e.lift true K.firstBand)

#print axioms SameFrame.targets
#print axioms SameFrame.regime
#print axioms SameFrame.regime_tail
#print axioms SameFrame.regime_exists
#print axioms SameFrame.flag

end Hilbert16.CleanRoom.JointGrowth
