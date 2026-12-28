import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
/-! # Relative comparisons through selections, corrections and cuts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} (p : Retention E D)

theorem MatchesAlongFree.selectAnchors (h : p.MatchesAlongFree)
    {old new : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new) :
    (p.selectAnchors hold hnew).MatchesAlongFree :=
  h

theorem MatchesAlongFree.adjustCoordinates (h : p.MatchesAlongFree)
    {old : ℕ → Space (E.n + E.k)} {new : ℕ → Space (D.n + D.k)}
    (oldSmall : Tendsto old atTop (𝓝 0)) (newSmall : Tendsto new atTop (𝓝 0))
    (oldFixed : ∀ a i, old a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0)
    (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + old a))
    (newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a)) :
    (p.adjustCoordinates oldSmall newSmall oldFixed newFixed oldRoom newRoom).MatchesAlongFree :=
  h

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

set_option backward.isDefEq.respectTransparency false in
/-- Each cut shrinks the two free domains. The relative condition on
the later old free room implies the earlier one; all retained values
are unchanged on the common restricted room. -/
theorem MatchesAlongFree.narrow (h : p.MatchesAlongFree)
    {U : Set (Space E.n)} {V : Set (Space E.k)}
    {U' : Set (Space D.n)} {V' : Set (Space D.k)}
    (oldCut : Stage.cuttable E.slots U V) (newCut : Stage.cuttable D.slots U' V')
    (oldAnchors : ∀ a, E.anchors.point a ∈ productSet U V)
    (newAnchors : ∀ a, D.anchors.point a ∈ productSet U' V') :
    (p.narrow oldCut newCut oldAnchors newAnchors).MatchesAlongFree := by
  let E' := E.narrowTo U V oldCut oldAnchors
  let D' := D.narrowTo U' V' newCut newAnchors
  let out := p.narrow oldCut newCut oldAnchors newAnchors
  intro W
  have cmp := h.pullback_free (K := D'.field.core) id
    (fun x hx => (newCut.choose 0).2.2.2 hx) (fun _ _ => rfl)
    (fun V => ⟨id,strictMono_id,V.ordinary_converges⟩) W
  filter_upwards [cmp,out.project_admitted_free W] with a prev admitted free
  have oldInside := admitted free
  have oldBefore : p.project (W.point a) ∈ E.field.core.realDomain := (oldCut.choose 0).2.2.2 oldInside
  have admBefore : p.FreeAdmitted (W.point a) := ((E.field.core.real_domain_product _).mp oldBefore).2
  have projected : Continuous (out.project (𝕜 := ℝ)) := by
    rw [out.project_eq]
    exact ContinuousLinearMap.continuous _
  filter_upwards [D'.field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually (E'.field.core.realDomain_open.mem_nhds oldInside),
    prev admBefore] with x hx hy eq
  refine ⟨hx,hy,eq.2.2.1,?_,eq.2.2.2.2⟩
  intro j
  have old := recutField_restriction U V (E.slots 0) (oldCut.choose 0) (oldCut.choose_spec.complex 0)
  have new := recutField_restriction U' V' (D.slots 0) (newCut.choose 0) (newCut.choose_spec.complex 0)
  exact (congrFun (new.scale x hx) (p.node j)).trans
    ((eq.2.2.2.1 j).trans (congrFun (old.scale (p.project x) hy) j).symm)

#print axioms MatchesAlongFree.selectAnchors
#print axioms MatchesAlongFree.adjustCoordinates
#print axioms MatchesAlongFree.narrow

end Hilbert16.CleanRoom.Retention
