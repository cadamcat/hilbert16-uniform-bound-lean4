import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The correction at a retained width store

The correction is formed on the actual retested stage. Its two
ordinary zero coefficients are established by the corresponding
ordinary limits on the retained real anchors.
Source: `04-calculus.tex:197–205,561–586,1121–1133`,
`05-elimination.tex:295–308`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention.SameStage

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive correction retains its unit limiting germ
when its literal expression is raised to the matched stage. -/
theorem raise_correction (same : p.SameStage s) (calculus : Packages.FormulaPacketClosure source)
    (v : Option (PacketFormula (E.d + 1) E.n E.m E.k)) (test : Correction E v) :
    Correction D (v.map p.raise) := by
  cases v with
  | none => exact True.intro
  | some f =>
    obtain ⟨g,fg,admitted,old,positive,coeff⟩ := test
    obtain rfl := eq_of_heq fg
    have newAdmitted := same.admissible g admitted
    obtain ⟨new,_,_⟩ := (calculus.1 D).1 (p.raise g) newAdmitted
    obtain ⟨newPositive,_,⟨M⟩⟩ := same.retested_positive g old positive new
    have oldResult := E.history.packet_result g (Option.some_get old).symm
    have newResult := D.history.packet_result (p.raise g) (Option.some_get new).symm
    obtain ⟨L⟩ := limit_of_positive _ oldResult.complex positive
    obtain ⟨r₁,hr₁,left⟩ := oldResult.uniform_on_anchors L
    obtain ⟨r₂,hr₂,right⟩ := newResult.uniform_on_anchors M
    have limits := same.matched_ordinary_limits g hr₁ hr₂ left right
    refine ⟨p.raise g,HEq.rfl,newAdmitted,new,newPositive,?_⟩
    intro sign
    have oldGerm := (L.zero_coefficient sign).symm.trans (coeff sign)
    have oldValue : (fun t => (L.value t : ℂ)) =ᶠ[𝓝 E.b] fun _ => 1 := by
      apply Germ.coe_eq.mp
      change ((fun t => (L.value t : ℂ)) : Germ (𝓝 E.b) ℂ) = 1
      exact congrArg Subtype.val oldGerm
    let project : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
    have atBase : project D.b = E.b := funext p.base
    have track : Tendsto project (𝓝 D.b) (𝓝 E.b) := atBase ▸ project.continuous.tendsto D.b
    have newValue : (fun t => (M.value t : ℂ)) =ᶠ[𝓝 D.b] fun _ => 1 := by
      filter_upwards [limits,track.eventually oldValue] with t read one
      exact (congrArg Complex.ofReal read).trans one
    rw [M.zero_coefficient]
    apply Subtype.ext
    exact Germ.coe_eq.mpr newValue

#print axioms raise_correction

end Hilbert16.CleanRoom.Retention.SameStage
