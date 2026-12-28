import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.Calculus.ListedOnAppend
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ConstantLaw
import Hilbert16.CleanRoom.DisplayedMonomial
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawPolynomialRule
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.FramePolynomial.Atom
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The constant zero on the selected passive chart

The nullary polynomial keeps the actual refined chart and the tail of
its references. Its coefficients are zero in both signs. It is appended
to the recorded one-member list of the refined core by the rule of the
law of a list for a polynomial, so the calculation keeps its record.
Source: `04-calculus.tex:185–196,223–241,407–432,1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveProjection

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Hilbert16.FramePolynomial JointGrowth

/-- Append the nullary polynomial to the recorded one-member list of the selected core.
The constant core keeps all of the real reference points. -/
theorem passiveZero_isSome {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (joint : ListedJoint) (D : RealFlagCoordinates F n b) {Z : PacketCore Tag F n b}
    (law : UniformDatumLaw Z) (record : Recorded Z (fun _ : Fin 1 => Z))
    (covered : ∀ᶠ q in atTop, D.reference q ∈ Z.realDomain) :
    (passiveZero D law).isSome := by
  let out := framePolyAtom (Calculation.Constant.inputs Z) (.constant 0)
  let Y := out.core
  have cut : PacketRestriction Z Y :=
    ⟨rfl, rfl, rfl, rfl, polyRealDomain_subset _, polyRestrictionCofinal _⟩
  have inside (_ : Fin 1) : Inside Z Y.ordinaryDomain Y.freeDomain :=
    ⟨Y.ordinaryDomain_open, Y.ordinary_contains, Y.freeDomain_open,
      fun x hx => cut.real_subset ((Y.real_domain_product x).mpr hx)⟩
  have cutContext : PacketRestriction Z (recut Z _ _ (inside 0)) := by
    refine ⟨rfl, rfl, rfl, rfl, (inside 0).2.2.2, fun R => ?_⟩
    obtain ⟨Q, hQ, enters⟩ := cut.cofinal R
    exact ⟨Q, hQ, fun T => (enters T).mono fun _ hx => (Y.real_domain_product _).mp hx⟩
  obtain ⟨_, regime, _⟩ := packetRestriction_regime_tail_exists cutContext law.choose.regime
    (PacketRequest.nonempty m n k b).some
  obtain ⟨t, L, index, same, room, listedLaw, -, -⟩ := record
  have recorded := recorded_of_append_selected (X := fun _ : Fin 1 => Z) joint out index same room inside regime
    (listedLaw.polynomial (Calculation.Constant.inputs Z) (.constant 0) (index 0) (same 0) (index ∘ Fin.elim0)
      fun i => i.elim0)
  have charts (V : ServedChart Z) (near : Set (ComplexSpace n)) (order : ℕ)
      (h : ListedOn V near order (fun _ : Fin 1 => Z)) :
      ListedOn (V.recut (inside 0)) near order
        (Fin.snoc (fun i => recut Z Y.ordinaryDomain Y.freeDomain (inside i)) Y :
          Fin (0 + 1 + 1) → PacketCore Tag F n b) :=
    h.append_recut Y (fun _ index' same' law' => ⟨out, rfl, law'.polynomial (Calculation.Constant.inputs Z)
      (.constant 0) (index' 0) (same' 0) (index' ∘ Fin.elim0) fun i => i.elim0⟩) inside
      ⟨_, (regime.admissible 0).2⟩
  have real (x : Space (n+k)) (hx : x ∈ Y.realDomain) :
      Y.realFunction x = ((0 : ℝ) : ℂ) := Calculation.Constant.value Z 0 x hx
  have identity : RootExpression.joint (.constant 0)
      (Fin.elim0 : Fin 0 → PacketCore Tag F n b) Y := Calculation.Constant.identity Z 0
  have zeroGerm :
      ComplexOrdinaryGerm.ofFun (x := b) (fun _ : Space n => (0 : ℂ)) analyticAt_const = 0 :=
    Subtype.ext rfl
  have series : Y.tree.array.IsZero := by
    intro sign ν
    have formal := identity.2.2.2.1 sign
    have zero : (Y.tree.array sign).toHahnSeries = 0 := by
      simpa [PacketPolynomial.series,zeroGerm] using formal
    exact congrArg (fun h => h.coeff ν) zero
  have tail : ∀ᶠ q in atTop, D.reference q ∈ Y.realDomain := by
    filter_upwards [covered] with q hq
    change D.reference q ∈ polyRealDomain (Calculation.Constant.inputs Z)
    exact ⟨hq,mem_iInter.mpr fun i => i.elim0⟩
  unfold passiveZero
  exact Calculation.success cut inside ⟨recorded, charts⟩ real ⟨series, tail, identity⟩

#print axioms passiveZero_isSome

end Hilbert16.CleanRoom.PrimitiveProjection
