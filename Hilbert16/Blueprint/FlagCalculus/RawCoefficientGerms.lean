import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.RawTruncationRefinement
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Original raw coefficient germs on finite common rooms

Two finite coefficient rooms using the same lifted old determination
represent the same original raw functions on their overlap. Their unknown
derivatives are compared before either root graph is substituted.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- All finite unknown Wirtinger derivatives depend only on the actual
local germ. This is equality of derivatives of functions, rather than
differentiation of numerical asymptotic estimates. -/
theorem unknownWirtingerJet_eventuallyEq {q : ℕ} {f g : ComplexSpace q → ℂ}
    {x : ComplexSpace q} (h : f =ᶠ[𝓝 x] g) (word : List (Fin q)) :
    unknownWirtingerJet word f =ᶠ[𝓝 x] unknownWirtingerJet word g := by
  induction word with
  | nil => exact h
  | cons i word ih =>
      have hd := ih.fderiv (𝕜 := ℝ)
      filter_upwards [hd] with y hy
      simp only [unknownWirtingerJet, hy]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m}

namespace FiniteOwningCoefficientField

variable (C D : FiniteOwningCoefficientField P sign band)

/-- The original raw packet overlap identifies actual coefficients on
their genuine common room. The two finite raw lists may differ.
Source: 04-calculus.tex:95–100,239–241,1033–1048. -/
theorem coefficient_overlap (lift : C.lift = D.lift) (a : ℝ)
    (ha : a ∈ insert 0 C.terms) (ha' : a ∈ insert 0 D.terms) :
    Set.EqOn (C.coefficient a) (D.coefficient a) (C.outer.tube ∩ D.outer.tube) := by
  intro z hz
  funext i
  obtain ⟨r, hr⟩ := C.actual a ha z.1 z.2 hz.1 i
  obtain ⟨s, hs⟩ := D.actual a ha' z.1 z.2 hz.2 i
  have htag := r.same_lift.trans (lift.trans s.same_lift.symm)
  have h := ((P.equation i).raw sign (PacketLabel.child band 0 a)).overlap
    r.representative s.representative htag ⟨r.contains, s.contains⟩
  exact hr.trans (h.trans hs.symm)

/-- The coefficient equality holds as an unknown-variable germ while
the source coordinates remain independent and fixed. -/
theorem coefficient_unknown_germ (lift : C.lift = D.lift) (a : ℝ)
    (ha : a ∈ insert 0 C.terms) (ha' : a ∈ insert 0 D.terms)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube)
    (i : Fin q) :
    (fun x => C.coefficient a (z.1, x) i) =ᶠ[𝓝 z.2]
      (fun x => D.coefficient a (z.1, x) i) := by
  have hopen : IsOpen {x : ComplexSpace q | (z.1, x) ∈ C.outer.tube ∩ D.outer.tube} :=
    (C.outer.tube_open.inter D.outer.tube_open).preimage
      (continuous_const.prodMk continuous_id)
  filter_upwards [hopen.mem_nhds hz] with x hx
  exact congrFun (C.coefficient_overlap D lift a ha ha' hx) i

/-- Every actual finite unknown Taylor tensor agrees on the common
room, before evaluating either outer root. -/
theorem unknown_jet_overlap (lift : C.lift = D.lift) (a : ℝ)
    (ha : a ∈ insert 0 C.terms) (ha' : a ∈ insert 0 D.terms)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube)
    (i : Fin q) (word : List (Fin q)) :
    unknownWirtingerJet word (fun x => C.coefficient a (z.1, x) i) z.2 =
      unknownWirtingerJet word (fun x => D.coefficient a (z.1, x) i) z.2 :=
  (unknownWirtingerJet_eventuallyEq
    (C.coefficient_unknown_germ D lift a ha ha' z hz i) word).self_of_nhds

end FiniteOwningCoefficientField

#print axioms unknownWirtingerJet_eventuallyEq
#print axioms FiniteOwningCoefficientField.coefficient_overlap
#print axioms FiniteOwningCoefficientField.coefficient_unknown_germ
#print axioms FiniteOwningCoefficientField.unknown_jet_overlap

end Hilbert16.Blueprint
