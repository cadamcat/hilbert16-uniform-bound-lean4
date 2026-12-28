import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.DirectPromotionWidth
import Hilbert16.CleanRoom.Tools.PromotionAtHits
/-! # The exact promotion at the retested last coordinate

The independent added residual and the affine reference multiplier
specify the actual promotion at the completed ordinary chart. The
last old physical coordinate equals the signed reference width
at the selected inputs, and the regular solve retains exact hits
and the available power room. Source: `05-elimination.tex:100–117,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {W K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected signed width is realized by a single actual
promotion, with the old physical coordinate read at every output
input and a precise trace position for its consumed residual. -/
theorem promote_last_with_log (calculus : Packages.FormulaPacketClosure source)
    (l : ℕ) (dim : K.n = l+1) (p : Retention W K) (pass : p.Passive)
    (positive : 0 < W.n) (one : K.n+K.k = W.n+W.k+1)
    (zero : K.b (Fin.cast dim.symm (Fin.last l)) = 0)
    (w : StageWidth K) (log : w.logRemainder K) (sign : Bool)
    (hit : ∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim.symm (Fin.last l))) =
      w.current K (K.anchors.point a) * lateralSign sign) :
    ∃ (E : Endpoint source) (S : Segment K K E) (c : Space l) (q : Promotion l K.m K.k),
      S.Plain ∧ S.Hits ∧ E.n = l ∧ q.sign = sign ∧ q.exponent = w.exponent ∧
      S.changes = [.promotion (K.d+1) c q none] ∧
      Fin.cast (by rw [dim]) q.directSlot ∉ range p.position ∧
      (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim.symm (Fin.last l))) =
        w.current K (S.input x) * lateralSign sign) ∧
      (∀ {k' : ℕ} (f : Fin k' → Fin K.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice f K.anchors.point) K.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ S.index) pw
          (frozenSlice (fun j => Fin.cast S.sameFree (f j)) E.anchors.point) E.field.core.realDomain) := by
  rcases K with ⟨Tag,M,K',N,d,G,base,Y,B,H⟩
  change N = l+1 at dim
  subst N
  have baseSplit : ∃ c : Space l, base = Fin.append c (0 : Space 1) := by
    refine ⟨fun j => base j.castSucc,?_⟩
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · change base (Fin.last l) = Fin.append (fun j : Fin l => base j.castSucc) (0 : Space 1) (Fin.natAdd l 0)
      rw [Fin.append_right]
      exact zero
    · change base j.castSucc = Fin.append (fun j : Fin l => base j.castSucc) (0 : Space 1) (Fin.castAdd 1 j)
      rw [Fin.append_left]
  obtain ⟨c,rfl⟩ := baseSplit
  obtain ⟨q,signEq,expEq,residual,width,reg⟩ := H.direct_promotion_width p pass positive one w log sign
  have calibration : ∀ᶠ a in atTop, B.point a (Fin.castAdd K' (Fin.last l)) =
      H.value q.width.formula (B.point a) * lateralSign q.sign := by
    filter_upwards [hit] with a ha
    rw [signEq]
    have eq := congrFun width (B.point a)
    change q.width.current H.endpoint (B.point a) = w.current H.endpoint (B.point a) at eq
    exact ha.trans (congrArg (· * lateralSign sign) eq.symm)
  obtain ⟨Tag',Z,D,H',S,plain,hits,steps,erase,read,points,room⟩ := H.promotion_at_eventual_values calculus q reg calibration
  refine ⟨H'.endpoint,S,c,q,plain,hits,rfl,signEq,expEq,steps,residual,?_,?_⟩
  · intro x hx
    rw [plain.input]
    have eq := read x hx
    rw [signEq] at eq
    exact eq.trans (congrArg (· * lateralSign sign) (congrFun width (S.atStart x)))
  · intro k' f ρ pw unit initial
    have eq : (fun j => Fin.cast S.sameFree (f j)) = f := by funext j; simp
    rw [eq]
    exact room f ρ pw unit initial

#print axioms promote_last_with_log

end Hilbert16.CleanRoom.Endpoint
