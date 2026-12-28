import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedPromotionRatio
import Hilbert16.CleanRoom.Tools.CompletedPromotionWidthTests
import Hilbert16.CleanRoom.Tools.CompletedResidualEdges
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedBackground
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial residual chain at a completed reference regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space (N+1)}
  {Y : Fin (d+1) → RealPacketField Tag G (N+1) c}
  {B B' : PacketRegimeWitness (Y 0).core} {X : Endpoint source}

variable {Tag₀ Tag₀' : Type} {N₀ N₀' d₀ d₀' : ℕ} {c₀ : Space N₀} {c₀' : Space N₀'}
  {Y₀ : Fin (d₀+1) → RealPacketField Tag₀ G N₀ c₀}
  {Y₀' : Fin (d₀'+1) → RealPacketField Tag₀' G N₀' c₀'}
  {B₀ : PacketRegimeWitness (Y₀ 0).core} {B₀' : PacketRegimeWitness (Y₀' 0).core}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual initial residual chain transfers to a new reference
regime of the same fields when the reference tracks the old
anchors. Its structural tests and retained embeddings are preserved.
The ordinary tracked-background theorem gives the normalized
bounded-residual ratio; the free-residual case uses the zero
background partial at the completed added input. -/
theorem completed_initial_chain_at_stage (H : StageHistory source Y B) (H' : StageHistory source Y B')
    (H₀ : StageHistory source Y₀ B₀) (H₀' : StageHistory source Y₀' B₀')
    (ret : Retention X H₀.endpoint) (ret' : Retention X H₀'.endpoint)
    (nodeEq : ret'.node = ret.node) (freeEq : ret'.free = ret.free)
    (p : Promotion N M K) (v : Option (PacketFormula (d+1) (N+1) M K))
    (old : ResidualChain p ret H.endpoint (p.width.corrected v) p.directSlot True)
    (correction : Correction H.endpoint v) (correction' : Correction H'.endpoint v)
    (regular : (p.width.corrected v).Regular H'.endpoint)
    (calculus : Packages.FormulaPacketClosure source)
    (z : Fin ((N+1)+K)) (s : ℕ → ℕ) (hs : StrictMono s) (track : Tracks B.point c B'.point s)
    (fixed : ∀ j, p.residual = .free j → j ∉ range ret'.free →
      ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
        Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single (Fin.natAdd (N+1) j) 1) i = 0) :
    ResidualChain p ret' H'.endpoint (p.width.corrected v) p.directSlot True ∧
      LogSensitivity H'.endpoint (p.width.corrected v) p.directSlot z (if v.isSome then 1/2 else 1) := by
  obtain ⟨same,r,node,sole,dep,first,adj,unit,free,_,test⟩ := old
  simp only [Fin.cast_eq_self] at sole test
  let w : Width (d+1) (N+1) M K := p.width
  have raw : w.Regular H.endpoint := Width.regular_of_log H.endpoint w (Or.inr ⟨p.constant,p.remainder,rfl⟩)
  have raw' : w.Regular H'.endpoint := Width.regular_of_log H'.endpoint w (Or.inr ⟨p.constant,p.remainder,rfl⟩)
  have oldRatio := (Width.corrected_ratio_option raw v correction calculus p.directSlot node).1.mp test
  have inside : ∀ᶠ a in atTop, B'.point a ∈ (Y 0).core.realDomain := Eventually.of_forall B'.admissible
  have large (i : Fin M) : Tendsto (fun a => (Y 0).scale (B'.point a) i) atTop atTop := by
    refine (B'.flag.diverges i).congr fun a => ?_
    rw [RealPacketField.scale,dite_eq_left (B'.admissible a)]
    exact B'.flag_scale a i
  have new := sole.raw_transfer_ratio (w := w) rfl HEq.rfl HEq.rfl (fun i => (dep i).2) first adj unit
    (fun j hj => (free j hj).2) (fun i => (Y i).value) H.chain.tracked_background oldRatio track inside large
    (fun j hj => fixed j hj (by rw [freeEq]; exact (free j hj).1))
  have structural := sole.on_tracking hs (track.tendsto_sub B.ordinary_converges)
  have coefficient (i : Fin r) (hi : i.val = 0) : w.exponent (node i) ≠ 0 := by
    intro hz
    have nonzero := first i hi
    change p.exponent (node i) = 0 at hz
    rw [hz,abs_zero] at nonzero
    norm_num at nonzero
  obtain ⟨growth,ratio,sensitivity⟩ := Width.corrected_promotion_tests raw' v correction' regular calculus
    p.directSlot z node coefficient new.1 new.2
  refine ⟨⟨rfl,r,node,structural,?_,first,adj,unit,?_,growth,ratio⟩,sensitivity⟩
  · intro i
    rw [nodeEq]
    exact dep i
  · intro j hj
    rw [freeEq]
    exact free j hj

/-- The initial chain when its tested station is the inserted
start itself. -/
theorem completed_initial_chain (H : StageHistory source Y B) (H' : StageHistory source Y B')
    (ret : Retention X H.endpoint) (ret' : Retention X H'.endpoint)
    (nodeEq : ret'.node = ret.node) (freeEq : ret'.free = ret.free)
    (p : Promotion N M K) (v : Option (PacketFormula (d+1) (N+1) M K))
    (old : ResidualChain p ret H.endpoint (p.width.corrected v) p.directSlot True)
    (correction : Correction H.endpoint v) (correction' : Correction H'.endpoint v)
    (regular : (p.width.corrected v).Regular H'.endpoint)
    (calculus : Packages.FormulaPacketClosure source)
    (z : Fin ((N+1)+K)) (s : ℕ → ℕ) (hs : StrictMono s) (track : Tracks B.point c B'.point s)
    (fixed : ∀ j, p.residual = .free j → j ∉ range ret'.free →
      ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
        Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single (Fin.natAdd (N+1) j) 1) i = 0) :
    ResidualChain p ret' H'.endpoint (p.width.corrected v) p.directSlot True ∧
      LogSensitivity H'.endpoint (p.width.corrected v) p.directSlot z (if v.isSome then 1/2 else 1) := by
  exact completed_initial_chain_at_stage H H' H H' ret ret' nodeEq freeEq p v old correction correction' regular calculus z s hs track fixed

#print axioms completed_initial_chain_at_stage
#print axioms completed_initial_chain

end Hilbert16.CleanRoom.StageHistory
