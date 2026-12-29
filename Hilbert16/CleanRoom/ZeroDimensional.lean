import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.OrdinaryLimit
/-! # Exact elimination with no remaining ordinary coordinate -/

noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- Without ordinary variables the leading analytic coefficient of a field with a complex datum law is constant, so zero
values along a regime of the field force its array to vanish.
Source: `05-elimination.tex:687–708`, `03-separation.tex:228–253`. -/
theorem _root_.Hilbert16.CleanRoom.zero_data_no_ordinary {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (Q : RealPacketField Tag F n b)
    (law : Hilbert16.LocalElimination.ComplexDatumLaw Q.core)
    (W : PacketRegimeWitness Q.core) (dim : n = 0) (zero : ∀ a, Q.value (W.point a) = 0) :
    Q.core.tree.array.IsZero := by
  by_contra nz
  have : Subsingleton (Space n) := by rw [dim]; infer_instance
  obtain ⟨ν,⟨sg,nonzero⟩,_,paired,limit⟩ := realLeadingSeparation law.choose nz
  obtain ⟨request,_,_,converge⟩ := limit (PacketRequest.nonempty m n k b).some
  obtain ⟨N,S,points⟩ := packetRegime_targets_tail W request
  have norm (a : ℕ) : S.normalizedValue ν a = 0 := by
    have eq : Q.value (S.point a) = 0 := by
      rw [points]
      exact zero (a + N)
    rw [Target.normalized (P := Q), eq, mul_zero, Complex.ofReal_zero]
  let g := Q.core.coefficient true (exponentCoordinates m ν)
  let f := fun t : Space n => g.value (fun j => (t j : ℂ))
  have coeff (a : ℕ) : S.coefficientValue ν a = f b := by
    exact congrArg f (Subsingleton.elim (fun j => S.point a (Fin.castAdd k j)) b)
  have constant : Tendsto (fun _ : ℕ => -(f b)) atTop (𝓝 0) := by
    simpa only [norm,coeff,zero_sub] using converge S
  have vanishes : f b = 0 := neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds constant)
  have germ : (Q.core.tree.array true).coeff ν = 0 := by
    apply Subtype.ext
    have eq : (f : Germ (𝓝 b) ℂ) =
        ((Q.core.tree.array true).coeff ν : Germ (𝓝 b) ℂ) :=
      g.coefficient_germ.trans (by rw [exponentOfCoordinates_coordinates])
    rw [← eq]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun t => (congrArg f (Subsingleton.elim t b)).trans vanishes
  apply nonzero
  cases sg
  · exact paired.symm.trans germ
  · exact germ

end Hilbert16.CleanRoom.Endpoint
