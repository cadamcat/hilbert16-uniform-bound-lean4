import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Width and correction admission at completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V : Endpoint source}
  {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The regular width has the same positive limiting unit on any
regime of its literal field list. This includes the corrected
completed reference, whose added coordinates may have moved. -/
theorem Width.regular_on_fields (w : StageWidth U) (regular : w.Regular U)
    (calculus : Packages.FormulaPacketClosure source) (ref : U.FieldsAt V x t) :
    ∃ w' : StageWidth V, HEq w' w ∧ w'.Regular V := by
  obtain ⟨B',H',rfl,_,_,_⟩ := ref
  obtain ⟨adm,bound,c,pos,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 U).1 w.unit adm
  have positive := result.2.2.2 bound
  obtain ⟨_,⟨L⟩⟩ := pay positive
  let Q := (U.history.packet w.unit).get ok
  have old : Result (fun i => (U.slots i).core) U.anchors (U.history.value w.unit) Q := result
  have new := old.reanchor B'
  refine ⟨w,HEq.rfl, U.history.admissible_reanchor calculus B' w.unit adm,
    new.boundedNear_of_positive positive,c,pos,?_⟩
  have oldlim := old.anchor_limit L
  have newlim := new.anchor_limit L
  have complex : Tendsto (fun a => (U.history.value w.unit (U.anchors.point a) : ℂ)) atTop (𝓝 (c : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp lim
  rw [tendsto_nhds_unique oldlim complex] at newlim
  exact (Complex.continuous_re.continuousAt.tendsto.comp newlim).congr fun a => by rfl

set_option backward.isDefEq.respectTransparency false in
/-- The relative correction is calculated on exactly the same field
list and has the same signed exponent-zero coefficients. -/
theorem Correction.on_fields {d n m k : ℕ} {v : Option (PacketFormula d n m k)}
    (h : Correction U v) (calculus : Packages.FormulaPacketClosure source) (ref : U.FieldsAt V x t) :
    Correction V v := by
  obtain ⟨B',H',rfl,_,_,_⟩ := ref
  cases v with
  | none => trivial
  | some f =>
    obtain ⟨g,eq,adm,ok,pos,coeff⟩ := h
    have ok' : (H'.packet g).isSome := by
      change (g.interpret U.slots B').isSome
      rw [← PacketFormula.interpret_regime_irrel U.slots U.anchors B' g]
      exact ok
    have field := Stage.interpreted_regime_irrel U.slots U.anchors B' g ok ok'
    refine ⟨g,eq,U.history.admissible_reanchor calculus B' g adm,ok',?_,?_⟩
    · change ((g.interpret U.slots B').get ok').Positive
      rw [← field]
      exact pos
    · change ∀ sign, (((g.interpret U.slots B').get ok').core.tree.array sign).coeff 0 = 1
      rw [← field]
      exact coeff

#print axioms Width.regular_on_fields
#print axioms Correction.on_fields

end Hilbert16.CleanRoom
