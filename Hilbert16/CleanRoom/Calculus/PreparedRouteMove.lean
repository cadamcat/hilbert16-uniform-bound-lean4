import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
/-! # Ordinary changes on the actually selected prepared fields -/

noncomputable section

namespace Hilbert16.CleanRoom.Move

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {Tag : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {LaterWords : PacketRequest m l k c → PacketRequest m l k c → Prop}

private theorem snoc_zero_tends {r : ℕ} :
    Tendsto (fun t : Space r => (Fin.snoc t 0 : Space (r + 1))) (𝓝 0) (𝓝 0) := by
  let lift : Space r → Space (r + 1) := fun t => Fin.snoc t 0
  have hc : Continuous lift := by
    apply continuous_pi
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [lift, Fin.snoc_last] using (continuous_const : Continuous (fun _ : Space r => (0 : ℝ)))
    | cast j => simpa only [lift, Fin.snoc_castSucc] using (continuous_apply j : Continuous fun t : Space r => t j)
  have base : lift 0 = 0 := by
    funext i
    induction i using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ => ℝ) _ _
    | cast j => exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ j
  have h : Tendsto lift (𝓝 0) (𝓝 (lift 0)) := hc.continuousAt
  simpa only [base, lift] using h

private theorem ordinary_tends (M : Move b c) : Tendsto M.ordinary (𝓝 c) (𝓝 b) := by
  cases M with
  | affine b c L =>
    have h : Tendsto (affineOrdinaryMap b c L) (𝓝 c) (𝓝 (affineOrdinaryMap b c L c)) :=
      (affineOrdinaryMap_analytic b c L c).continuousAt
    simpa only [Move.ordinary, affineOrdinaryMap_base] using h
  | @passive n q b r _ _ =>
    let project := passiveOrdinaryProjection (𝕜 := ℝ) n q
    have h : Tendsto project (𝓝 (Fin.append b r)) (𝓝 (project (Fin.append b r))) :=
      project.continuous.continuousAt
    simpa only [Move.ordinary, project, passiveOrdinaryProjection_point] using h
  | «section» _ => exact snoc_zero_tends

/-- The selected ordinary substitution carries the whole list on its
prepared record, with the actual physical projection of its anchors.
Source: `04-calculus.tex:95–127,223–241,1107–1137`;
`05-elimination.tex:35–58,723–748,878–941`. -/
structure PreparedMove (LaterWords : PacketRequest m l k c → PacketRequest m l k c → Prop)
    (M : Move b c) (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) where
  cores : Fin (d + 1) → PacketCore Tag F l c
  prepared : PreparedRecorded LaterWords (cores 0) cores
  compatible : Compatible (cores 0) cores
  domains : ∀ i, (cores i).realDomain = (cores 0).realDomain
  pulled : ∀ i, Stage.Pull M.ordinary (M.input k) (M.complexInput k) (Y i) (cores i)
  clock : ℕ → ℕ
  strict : StrictMono clock
  along : RegimeAt (cores 0) (M.sample k (B.point ∘ clock))

namespace PreparedMove

variable {M : Move b c} (step : PreparedMove LaterWords M Y B)

def slots (i : Fin (d + 1)) : RealPacketField Tag F l c :=
  realize (step.cores i) (step.prepared.complex i) fun x hx => by
    rw [((step.pulled i).2.2.1 x hx).1, Complex.ofReal_im]

def regime : PacketRegimeWitness (step.slots 0).core :=
  step.along.choose

/-- This actual ordinary move preserves the free inputs and the scales
of the literal substituted scalar. Source: `05-elimination.tex:35–58,723–748`. -/
def scalarMap (i : Fin (d + 1)) : RealPacketMap (Y i) (step.slots i) where
  map := M.input k
  analytic := fun x _ => M.analytic x
  admissible := fun x hx => ((step.pulled i).2.1 x).mp hx
  actual_pullback x hx := (congrArg Complex.re ((step.pulled i).2.2.1 x hx).1).trans (Complex.ofReal_re _)
  oldNode := (OrderIso.refl _).toOrderEmbedding
  oldFree := Function.Embedding.refl _
  free_node := fun _ => rfl
  free_input := fun x _ j => M.free x j
  current_scale x hx j :=
    (congrFun (Stage.scalar_scale _ x hx).2 j).symm.trans (congrFun ((step.pulled i).2.2.1 x hx).2 j)

end PreparedMove

end Hilbert16.CleanRoom.Move
