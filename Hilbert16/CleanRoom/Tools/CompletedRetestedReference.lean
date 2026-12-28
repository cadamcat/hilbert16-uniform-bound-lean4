import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # The retained reference records of a completed retest

Compare the earlier and final inputs on the same chronological
positions. The selected records of the completed block retain their
actual earlier values even if the new history adds independent
coordinates. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:383–401,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The selected reference of an already retested segment has a
matched ancestor in the next retest. Both ways of reading its old
records give the same selected old input. -/
theorem chronological.completed_reference (chron : p.chronological s) (B : Segment X I E)
    (aligned : B.ReferenceAligned)
    (primitive : ∃ (g : Retention E.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (J : Endpoint source) (h : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ),
      q.LiteralStart t ∧ q.chronological t ∧ p.sameInsertion q ∧
      J.path.length + E.path.length = K.path.length + I.path.length ∧
      (∀ᶠ a in atTop, t (J.indexAt K h a) = I.indexAt E B.earlier (s a)) ∧
      (∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (K.anchors.point a),
        (B.retention.compose q).project (J.inputAt K h x) = B.input (p.project x)) ∧
      ∀ᶠ a in atTop,
        q.project (J.inputAt K h (K.anchors.point a)) =
          q.project (J.anchors.point (J.indexAt K h a)) := by
  obtain ⟨J,h,q,t,skip,stage,ins,bound,len,full,first,receipt,time,maps⟩ := chron.alignedAncestor B.earlier
  obtain ⟨g,u,pg,sg⟩ := primitive
  have primJ : ∃ (g' : Retention I.first J.first) (u' : ℕ → ℕ), g'.Primitive u' ∧ q.sameInsertion g' := by
    rw [B.earlier.first_eq_RestrictionAncestorFields,h.first_eq_RestrictionAncestorFields]
    exact ⟨g,u,pg,sg.1.trans ins.1.symm,sg.2.1.trans ins.2.1.symm,sg.2.2.1,
      sg.2.2.2.trans ins.2.2.2.symm⟩
  obtain ⟨g',u',pg',sg'⟩ := primJ
  have qchron := receipt.chronological_of_primitive stage ins.2.2.1 bound first pg' sg'
  refine ⟨J,h,q,t,Or.inr ⟨qchron,stage.formulas,stage.leading,g',u',pg',sg'⟩,
    qchron,ins,by omega,time,?_,?_⟩
  · filter_upwards [maps] with a read
    filter_upwards [read] with x hx
    rw [Retention.compose_project,Function.comp_apply,hx]
    rfl
  · filter_upwards [maps,chron.1.2.1,chron.1.1.tendsto_atTop.eventually aligned,time,
      (Endpoint.indexAt_strictMono h).tendsto_atTop.eventually stage.2.1] with a read proj old clock hit
    rw [read.self_of_nhds,proj,old,hit,clock]

#print axioms chronological.completed_reference

end Hilbert16.CleanRoom.Retention
