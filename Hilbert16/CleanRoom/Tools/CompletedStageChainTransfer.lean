import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedAdmission
import Hilbert16.CleanRoom.Tools.CompletedComparedChain
import Hilbert16.CleanRoom.Tools.CompletedComparedEdges
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial promotion tests at an actual corresponding stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Endpoint.Earlier.frame {U V : Endpoint source} (h : U.Earlier V) :
    U.frame = V.frame := by
  rcases h with rfl | ⟨p,hp,rfl⟩
  · rfl
  · exact V.history.chain.path_frame p hp

namespace ResidualChain

variable {X I I' U V : Endpoint source} {l d : ℕ}
  {p : Promotion l I.m I.k} {v : Option (PacketFormula d (l+1) I.m I.k)}
  {p' : Promotion l I'.m I'.k} {v' : Option (PacketFormula d (l+1) I'.m I'.k)}
  {w : StageWidth U} {w' : StageWidth V}
  {ξ : Fin (U.n+U.k)} {ξ' z' : Fin (V.n+V.k)}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full residual-chain and logarithmic tests transfer to a
corresponding promotion station, which may have stored operands
since the matched start. The actual common fields are evaluated
at the original completed reference, and the uniform common
room transfers the structural absence-of-edge test. -/
theorem on_compared_stage (ret : Retention X I) (ret' : Retention X I')
    (frame : I.frame = U.frame) (frame' : I'.frame = U.frame)
    (node : HEq ret'.node ret.node) (free : HEq ret'.free ret.free)
    (dim : U.n = l+1) (count : d = U.d+1)
    (same : HEq p' p) (sameCorrection : HEq v' v)
    (old : ResidualChain p ret U w ξ True)
    (width : HEq w (p.width.corrected v)) (slot : HEq ξ p.directSlot)
    (width' : HEq w' (p'.width.corrected v')) (slot' : HEq ξ' p'.directSlot)
    (correction : Correction U v) (correction' : Correction V v') (regular : w'.Regular V)
    (calculus : Packages.FormulaPacketClosure source)
    {y : ℕ → Space (U.n+U.k)} {s : ℕ → ℕ}
    (ref : U.ComparedFieldsAt V y s) (regime : RegimeAt U.field.core y)
    (hs : StrictMono s) (track : Tracks U.anchors.point U.b y s)
    (fixed : (∃ j, p.residual = .free j) →
      ∀ᶠ a in atTop, ∀ i, i ∉ range U.F.freeNode →
        Target.backgroundPartial U.field.core (y a) (Pi.single ξ 1) i = 0)
    (room : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ V.field.core.realDomain,
      dist x (V.anchors.point a) < ρ → cast ref.space_eq x ∈ U.field.core.realDomain) :
    ResidualChain p' ret' V w' ξ' True ∧ LogSensitivity V w' ξ' z' (if v'.isSome then 1/2 else 1) := by
  rcases U with ⟨Tag,M,K,N,countU,G,c,Y,B,H⟩
  change N = l+1 at dim
  subst N
  change d = countU+1 at count
  subst d
  rcases I with ⟨Tag₀,M₀,K₀,N₀,d₀,G₀,c₀,Y₀,B₀,H₀⟩
  rcases I' with ⟨Tag₀',M₀',K₀',N₀',d₀',G₀',c₀',Y₀',B₀',H₀'⟩
  change (⟨M₀,K₀,G₀⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M,K,G⟩ at frame
  change (⟨M₀',K₀',G₀'⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M,K,G⟩ at frame'
  cases frame
  cases frame'
  obtain ⟨Tag',Z,B',H',rfl,_,points,_,common⟩ := ref
  obtain ⟨W,read⟩ := regime
  have sameP : p' = p := eq_of_heq same
  subst p'
  have sameV : v' = v := eq_of_heq sameCorrection
  subst v'
  obtain rfl := eq_of_heq width
  obtain rfl := eq_of_heq width'
  obtain rfl := eq_of_heq slot
  obtain rfl := eq_of_heq slot'
  have shared : W.point = B'.point := read.trans points.symm
  have tracking : Tracks B.point c B'.point s := by rwa [points]
  have admitted : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ (Z 0).core.realDomain,
      dist x (B'.point a) < ρ → x ∈ (Y 0).core.realDomain := by
    obtain ⟨ρ,hρ,inside⟩ := room
    refine ⟨ρ,hρ,?_⟩
    filter_upwards [inside] with a ha x hx hd
    have read := ha x hx hd
    change cast _ x ∈ (Y 0).core.realDomain at read
    simpa only [cast_eq] using read
  have fixed' : ∀ j, p.residual = .free j → j ∉ range ret'.free →
      ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
        Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single (Fin.natAdd (l+1) j) 1) i = 0 := by
    intro j hj _
    have zero := fixed ⟨j,hj⟩
    rw [← points] at zero
    change ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
      Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single p.directSlot 1) i = 0 at zero
    simpa only [Promotion.directSlot,hj] using zero
  have edge : ∀ i, Factors.used G p.exponent i →
      noBackgroundEdge B.point (Y 0).core.realDomain p.directSlot (fun x => (Y 0).core.realBackgroundFunction x i) →
      noBackgroundEdge B'.point (Z 0).core.realDomain p.directSlot (fun x => (Z 0).core.realBackgroundFunction x i) :=
    fun i used h => common.noBackgroundEdge_on_tracking hs tracking used.1 admitted h
  exact H.completed_compared_chain_at_stage H' H₀ H₀' ret ret' (eq_of_heq node) (eq_of_heq free) p v old
    correction correction' regular calculus z' s tracking shared common fixed' edge

#print axioms Endpoint.Earlier.frame
#print axioms on_compared_stage

end ResidualChain
end Hilbert16.CleanRoom
