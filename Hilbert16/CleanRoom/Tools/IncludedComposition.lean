import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
/-! # Composing comparisons on an included room

When every point of the room of a later chart projects into the room of a
middle chart, the comparison of the later chart holds along every regime, so
its projected regimes are regimes of the middle chart on a further
subsequence, and a comparison of the middle chart composes with it.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D K : Endpoint source}

private theorem project_continuous_included (p : Retention E D) :
    Continuous (p.project (𝕜 := ℝ)) := by
  apply continuous_pi
  intro q
  induction q using Fin.addCases with
  | left i =>
    simp only [project,Fin.append_left]
    exact continuous_apply _
  | right j =>
    simp only [project,Fin.append_right]
    exact continuous_apply _

/-- On an included room the comparison along admitted regimes holds along
every regime. -/
theorem MatchesAlongFree.along_of_included {h : Retention D K} (hh : h.MatchesAlongFree)
    (incl : MapsTo h.project K.field.core.realDomain D.field.core.realDomain) : h.MatchesAlong := by
  intro W
  filter_upwards [hh W] with a near
  have inside := incl (W.admissible a)
  exact ⟨inside, near ((D.field.core.real_domain_product _).mp inside).2⟩

/-- Two comparisons along admitted regimes compose when the room of the later
chart projects into the room of the middle one. -/
theorem MatchesAlongFree.compose_included {g : Retention E D} {h : Retention D K}
    (hg : g.MatchesAlongFree) (hh : h.MatchesAlongFree)
    (incl : MapsTo h.project K.field.core.realDomain D.field.core.realDomain) :
    (g.compose h).MatchesAlongFree := by
  have along := hh.along_of_included incl
  intro W
  have later := hg.on_sequence (h.project ∘ W.point) fun φ hφ => by
    obtain ⟨s,hs,regime⟩ := along.projected_regime (reindex W φ hφ)
    exact ⟨s,hs,regime⟩
  filter_upwards [along W, later] with a nearH nearG
  intro adm
  have adm' : g.FreeAdmitted (h.project (W.point a)) := by
    unfold FreeAdmitted at adm ⊢
    rwa [compose_project, Function.comp_apply] at adm
  have pulled := (project_continuous_included h).continuousAt.eventually (nearG adm')
  filter_upwards [nearH.2, pulled] with x hx gx
  rw [compose_project, Function.comp_apply]
  refine ⟨hx.1, gx.2.1, hx.2.2.1.trans gx.2.2.1, fun i => ?_, fun i => ?_⟩
  · rw [compose_project, Function.comp_apply]
    exact (hx.2.2.2.1 (g.node i)).trans (gx.2.2.2.1 i)
  · rw [compose_project, Function.comp_apply]
    exact (hx.2.2.2.2 (g.slot i)).trans (gx.2.2.2.2 i)

/-- Two comparisons after front runs compose when the room of the later chart
projects into the room of the middle one: the erasures compose on that room. -/
theorem FrontMatch.compose_included {g : Retention E D} {h : Retention D K}
    (hg : g.FrontMatch) (hh : h.FrontMatch)
    (incl : MapsTo h.project K.field.core.realDomain D.field.core.realDomain) :
    (g.compose h).FrontMatch := by
  obtain ⟨mg,eg,rg⟩ := hg
  obtain ⟨mh,eh,rh⟩ := hh
  refine ⟨mg.compose_included mh incl, fun i t => eg i (eh 0 t), fun x hx hy => ?_⟩
  rw [compose_project, Function.comp_apply] at hy ⊢
  have mid := incl hx
  dsimp only
  rw [rh x hx mid]
  exact rg _ mid hy

#print axioms MatchesAlongFree.along_of_included
#print axioms MatchesAlongFree.compose_included
#print axioms FrontMatch.compose_included

end Hilbert16.CleanRoom.Retention
