import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.CompletedInitialChain
import Hilbert16.CleanRoom.Tools.CompletedPromotionRatio
import Hilbert16.CleanRoom.Tools.CompletedPromotionWidthTests
import Hilbert16.CleanRoom.Tools.CompletedRowNeighborhood
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackedBackground
import Hilbert16.CleanRoom.TrackedRegime
/-! # The initial chain on corresponding real fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag Tag' : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space (N+1)}
  {Y : Fin (d+1) → RealPacketField Tag G (N+1) c}
  {Z : Fin (d+1) → RealPacketField Tag' G (N+1) c}
  {B W : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  {X : Endpoint source}

variable {Tag₀ Tag₀' : Type} {N₀ N₀' d₀ d₀' : ℕ} {c₀ : Space N₀} {c₀' : Space N₀'}
  {Y₀ : Fin (d₀+1) → RealPacketField Tag₀ G N₀ c₀}
  {Y₀' : Fin (d₀'+1) → RealPacketField Tag₀' G N₀' c₀'}
  {B₀ : PacketRegimeWitness (Y₀ 0).core} {B₀' : PacketRegimeWitness (Y₀' 0).core}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At each shared actual completed reference the old and new width
functions have the same real germ and the same chain scale values.
Thus all numerical residual-chain and logarithmic sensitivity tests
transfer, with the same direct residual slot, after retesting on
corresponding fields. The structural absence of background edges
has its own uniform-room premise. -/
theorem completed_compared_chain_at_stage (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (H₀ : StageHistory source Y₀ B₀) (H₀' : StageHistory source Y₀' B₀')
    (ret : Retention X H₀.endpoint) (ret' : Retention X H₀'.endpoint)
    (nodeEq : ret'.node = ret.node) (freeEq : ret'.free = ret.free)
    (p : Promotion N M K) (v : Option (PacketFormula (d+1) (N+1) M K))
    (old : ResidualChain p ret H.endpoint (p.width.corrected v) p.directSlot True)
    (correction : Correction H.endpoint v) (correction' : Correction H'.endpoint v)
    (regular : (p.width.corrected v).Regular H'.endpoint)
    (calculus : Packages.FormulaPacketClosure source)
    (z : Fin ((N+1)+K)) (s : ℕ → ℕ) (track : Tracks B.point c B'.point s)
    (points : W.point = B'.point) (common : Stage.CommonAlong Y Z)
    (fixed : ∀ j, p.residual = .free j → j ∉ range ret'.free →
      ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
        Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single (Fin.natAdd (N+1) j) 1) i = 0)
    (edge : ∀ i, Factors.used G p.exponent i →
      noBackgroundEdge B.point (Y 0).core.realDomain p.directSlot (fun x => (Y 0).core.realBackgroundFunction x i) →
      noBackgroundEdge B'.point (Z 0).core.realDomain p.directSlot (fun x => (Z 0).core.realBackgroundFunction x i)) :
    ResidualChain p ret' H'.endpoint (p.width.corrected v) p.directSlot True ∧
      LogSensitivity H'.endpoint (p.width.corrected v) p.directSlot z (if v.isSome then 1/2 else 1) := by
  obtain ⟨same,r,node,sole,dep,first,adj,unit,free,_,test⟩ := old
  simp only [Fin.cast_eq_self] at sole test
  let w : Width (d+1) (N+1) M K := p.width
  have raw : w.Regular H.endpoint := Width.regular_of_log H.endpoint w (Or.inr ⟨p.constant,p.remainder,rfl⟩)
  have raw' : w.Regular H'.endpoint := Width.regular_of_log H'.endpoint w (Or.inr ⟨p.constant,p.remainder,rfl⟩)
  have oldRatio := (Width.corrected_ratio_option raw v correction calculus p.directSlot node).1.mp test
  have inside (a : ℕ) : B'.point a ∈ (Y 0).core.realDomain := by
    rw [← points]
    exact W.admissible a
  have large (i : Fin M) : Tendsto (fun a => (Y 0).scale (B'.point a) i) atTop atTop := by
    refine (W.flag.diverges i).congr fun a => ?_
    rw [← points,RealPacketField.scale,dite_eq_left (W.admissible a)]
    exact W.flag_scale a i
  have new := sole.raw_transfer_ratio (w := w) rfl HEq.rfl HEq.rfl (fun i => (dep i).2) first adj unit
    (fun j hj => (free j hj).2) (fun i => (Y i).value) H.chain.tracked_background oldRatio track
    (Eventually.of_forall inside) large (fun j hj => fixed j hj (by rw [freeEq]; exact (free j hj).1))
  let equal (x : Space ((N+1)+K)) := x ∈ (Y 0).core.realDomain →
    (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x
  have shared : ∀ᶠ a in atTop,
      ∀ᶠ x in 𝓝 (B'.point a),
        (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x := by
    filter_upwards [PacketRegimeWitness.eventually_interior_of_regimes B' equal common] with a ha
    have nearby := mem_interior_iff_mem_nhds.mp ha
    filter_upwards [nearby,(Y 0).core.realDomain_open.mem_nhds (inside a)] with x hx hy
    exact hx.2 hy
  have compare : ∀ᶠ a in atTop,
      fderiv ℝ (Real.log ∘ w.current H.endpoint) (B'.point a) (Pi.single p.directSlot 1) =
        fderiv ℝ (Real.log ∘ w.current H'.endpoint) (B'.point a) (Pi.single p.directSlot 1) ∧
      (Y 0).scale (B'.point a) = (Z 0).scale (B'.point a) := by
    filter_upwards [shared] with a eq
    have value := PacketFormula.eval_congr_germ eq w.formula
    have logEq : Real.log ∘ w.current H.endpoint =ᶠ[𝓝 (B'.point a)] Real.log ∘ w.current H'.endpoint :=
      value.mono fun _ h => congrArg Real.log h
    exact ⟨by rw [logEq.fderiv_eq] <;> rfl,eq.self_of_nhds.2⟩
  have ratio : Tendsto (fun a =>
      |fderiv ℝ (Real.log ∘ w.current H'.endpoint) (B'.point a) (Pi.single p.directSlot 1)| /
        ∏ i, (Z 0).scale (B'.point a) (node i)) atTop (𝓝 1) := by
    refine new.1.congr' ?_
    filter_upwards [compare] with a h
    change |fderiv ℝ (Real.log ∘ w.current H.endpoint) (B'.point a) (Pi.single p.directSlot 1)| /
      (∏ i, (Y 0).scale (B'.point a) (node i)) = _
    rw [h.1,h.2]
  have lower : ∀ᶠ a in atTop,
      1 ≤ |fderiv ℝ (Real.log ∘ w.current H'.endpoint) (B'.point a) (Pi.single p.directSlot 1)| := by
    filter_upwards [new.2,compare] with a ha h
    rw [← h.1]
    exact ha
  have structural : soleChain G p node B'.point (Z 0).core.realDomain p.directSlot
      (fun i x => (Z 0).core.realBackgroundFunction x i) True := by
    obtain ⟨a,b,c,d,e⟩ := sole
    refine ⟨a,b,c,d,fun h j hj i used notEdge => ?_⟩
    exact e h j hj i used (fun oldEdge => notEdge (edge i used oldEdge))
  have coefficient (i : Fin r) (hi : i.val = 0) : w.exponent (node i) ≠ 0 := by
    intro hz
    have nonzero := first i hi
    change p.exponent (node i) = 0 at hz
    rw [hz,abs_zero] at nonzero
    norm_num at nonzero
  obtain ⟨growth,ratio',sensitivity⟩ := Width.corrected_promotion_tests raw' v correction' regular calculus
    p.directSlot z node coefficient ratio lower
  refine ⟨⟨rfl,r,node,structural,?_,first,adj,unit,?_,growth,ratio'⟩,sensitivity⟩
  · intro i
    rw [nodeEq]
    exact dep i
  · intro j hj
    rw [freeEq]
    exact free j hj

/-- The initial chain when its tested station is the inserted
start itself. -/
theorem completed_compared_chain (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (ret : Retention X H.endpoint) (ret' : Retention X H'.endpoint)
    (nodeEq : ret'.node = ret.node) (freeEq : ret'.free = ret.free)
    (p : Promotion N M K) (v : Option (PacketFormula (d+1) (N+1) M K))
    (old : ResidualChain p ret H.endpoint (p.width.corrected v) p.directSlot True)
    (correction : Correction H.endpoint v) (correction' : Correction H'.endpoint v)
    (regular : (p.width.corrected v).Regular H'.endpoint)
    (calculus : Packages.FormulaPacketClosure source)
    (z : Fin ((N+1)+K)) (s : ℕ → ℕ) (track : Tracks B.point c B'.point s)
    (points : W.point = B'.point) (common : Stage.CommonAlong Y Z)
    (fixed : ∀ j, p.residual = .free j → j ∉ range ret'.free →
      ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
        Target.backgroundPartial (Y 0).core (B'.point a) (Pi.single (Fin.natAdd (N+1) j) 1) i = 0)
    (edge : ∀ i, Factors.used G p.exponent i →
      noBackgroundEdge B.point (Y 0).core.realDomain p.directSlot (fun x => (Y 0).core.realBackgroundFunction x i) →
      noBackgroundEdge B'.point (Z 0).core.realDomain p.directSlot (fun x => (Z 0).core.realBackgroundFunction x i)) :
    ResidualChain p ret' H'.endpoint (p.width.corrected v) p.directSlot True ∧
      LogSensitivity H'.endpoint (p.width.corrected v) p.directSlot z (if v.isSome then 1/2 else 1) := by
  exact completed_compared_chain_at_stage (W := W) H H' H H' ret ret' nodeEq freeEq p v old correction correction' regular calculus z s track points common fixed edge

#print axioms completed_compared_chain_at_stage
#print axioms completed_compared_chain

end Hilbert16.CleanRoom.StageHistory
