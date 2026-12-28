import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.MatchedNormalizationRead
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
/-! # The negligible coordinate on the chosen regular retest

The added ordinary variables occupy the passive initial block.
The normalized scalar of the original active calculation is therefore
the last ordinary input of the regular retest, and its values at the
matched anchors are negligible in the prescribed width.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J U K E : Endpoint source}

namespace Endpoint.Earlier

/-- An eventual identity holding on every regime pulls back along
an arbitrary actual chronological suffix. -/
theorem eventual_predicate_pullback (h : U.Earlier E) (test : Space (U.n+U.k) → Prop)
    (valid : ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop, test (W.point a))
    (W : PacketRegimeWitness E.field.core) :
    ∀ᶠ a in atTop, test (U.inputAt E h (W.point a)) := by
  apply eventually_of_subseq
  intro s hs
  obtain ⟨t,ht,V,eq⟩ := h.regime_pullback (reindex W s hs)
  refine ⟨t,?_⟩
  have old := valid V
  rw [eq] at old
  exact old

end Endpoint.Earlier

namespace Segment

set_option backward.isDefEq.respectTransparency false in
/-- The selected common room retains the last normalized coordinate
as well as its centered ordinary limit and all power bounds. -/
theorem matched_last_coordinate (B : Segment X X W) (plain : B.Plain) (hitsB : B.Hits)
    (Q : Segment X J U) (hitsQ : Q.Hits) (p : Retention W U) (pass : p.Passive)
    (map : ∀ x ∈ U.field.core.realDomain, Q.input x = B.input (p.project x))
    (admit : MapsTo p.project U.field.core.realDomain W.field.core.realDomain)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (base : W.b = 0)
    (normalize : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (v : ℕ → ℕ) (clock : Q.clock = B.index ∘ v) (ρ : ℕ → ℝ)
    (small : ∀ M : ℕ, ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ ρ a ^ M) :
    ∃ (l' : ℕ) (dim' : U.n = l'+1), U.b = 0 ∧
      (∀ x ∈ U.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
        x (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l')))) ∧
      ∀ M, ∀ᶠ a in atTop, |U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l')))| ≤ Q.hitScale ρ a ^ M := by
  have le : W.n ≤ U.n := by simpa using Fintype.card_le_of_injective p.ordinary p.ordinary.injective
  let l' := U.n - 1
  have dim' : U.n = l'+1 := by dsimp [l']; omega
  have last : p.ordinary (Fin.cast dim.symm (Fin.last l)) = Fin.cast dim'.symm (Fin.last l') := by
    apply Fin.ext
    rw [pass.1]
    simp only [Fin.val_cast,Fin.val_last]
    omega
  have zero : U.b = 0 := by
    funext j
    by_cases h : j ∈ range p.ordinary
    · obtain ⟨a,rfl⟩ := h
      rw [p.base,base]
      rfl
    · exact pass.2 j h
  have read (x : Space (U.n+U.k)) (hx : x ∈ U.field.core.realDomain) :
      X.history.value (X.division i nz) (Q.input x) = x (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l'))) := by
    rw [map x hx,normalize _ (admit hx)]
    change p.project x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))) = _
    rw [Retention.project,Fin.append_left,last]
  refine ⟨l',dim',zero,read,fun M => ?_⟩
  filter_upwards [(Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop.eventually (small M)] with a ha
  have matched := read _ (U.anchors.admissible a)
  have old := normalize _ (W.anchors.admissible (v (J.indexAt U Q.earlier a)))
  rw [hitsQ.exact_hit] at matched
  rw [hitsB.exact_hit] at old
  have eq : Q.index a = B.index (v (J.indexAt U Q.earlier a)) := by
    change Q.clock (J.indexAt U Q.earlier a) = _
    rw [clock]
    rfl
  rw [eq,old] at matched
  rw [← matched]
  exact ha

#print axioms Endpoint.Earlier.eventual_predicate_pullback
#print axioms matched_last_coordinate

end Segment
end Hilbert16.CleanRoom
