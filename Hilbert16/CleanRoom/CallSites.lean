import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormationConsequences
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SiteRoom
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # All analytic subexpressions of a computed formula -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} (X : Endpoint source)

def admitted (op : AnalyticCall (X.d+1) X.n X.m X.k) : Prop :=
  let site : AnalyticSite source := ⟨X,op⟩
  site.profile.isSome ∧ site.ordinaryRoom

/-- An original-site profile and its ordinary room require the arguments on that stage.
Source: `04-calculus.tex:197–209,623–652`, `05-elimination.tex:462–493`. -/
theorem admitted_iff_arguments {op : AnalyticCall (X.d+1) X.n X.m X.k}
    (wf : Stage.wellFormed X.slots X.anchors (.analytic op.arity op.eval op.room op.args)) :
    X.admitted op ↔ ∀ i, (X.history.packet (op.args i)).isSome := by
  constructor
  · intro h
    let site : AnalyticSite source := ⟨X, op⟩
    have profile : site.profile.isSome := h.1
    have some : (PacketFormula.collect (fun i => X.history.packet (op.args i))).isSome := by
      simpa only [site, AnalyticSite.profile, Option.isSome_map] using profile
    obtain ⟨Z, collected⟩ := Option.isSome_iff_exists.mp some
    exact fun i => Option.isSome_iff_exists.mpr ⟨Z i, PacketFormula.collect_result collected i⟩
  · exact AnalyticSite.room_of_arguments ⟨X, op⟩ wf

/-- The original-site profile claim for a successful calculation of the enclosing formula. -/
def AdmitsCalls (f : PacketFormula (X.d+1) X.n X.m X.k)
    (_ : Stage.wellFormed X.slots X.anchors f) (_ : (X.history.packet f).isSome) : Prop :=
  ∀ op ∈ f.calls, X.admitted op

/-- Formation on the original stage supplies the arguments read by each original-site profile.
Source: `04-calculus.tex:197–209,623–652`, `05-elimination.tex:264–281,452–493`. -/
theorem admits_calls_of_calculus (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (X.d+1) X.n X.m X.k) (adm : Stage.wellFormed X.slots X.anchors f) :
    ∀ op ∈ f.calls, X.admitted op := by
  induction f with
  | base | ordinary | const | monomial => simp [PacketFormula.calls]
  | add f g hf hg | mul f g hf hg =>
    intro op hop
    rw [PacketFormula.calls] at hop
    rcases List.mem_append.mp hop with left | right
    · exact hf adm.1 op left
    · exact hg adm.2 op right
  | deriv i f hf | freeDeriv i f hf =>
    rw [PacketFormula.calls]
    exact hf adm
  | analytic s G U fs ih =>
    intro op hop
    rw [PacketFormula.calls] at hop
    rcases List.mem_append.mp hop with old | last
    · obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp old
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact ih i (adm.2.2.2.1 i) op mem
    · obtain rfl := List.mem_singleton.mp last
      apply (X.admitted_iff_arguments (op := ⟨s,G,U,fs⟩) adm).mpr
      intro i
      obtain ⟨ok, _, _⟩ := (calculus.1 X).1 (fs i) (adm.2.2.2.1 i)
      exact ok

#print axioms admits_calls_of_calculus
#print axioms admitted_iff_arguments

end Hilbert16.CleanRoom.Endpoint
