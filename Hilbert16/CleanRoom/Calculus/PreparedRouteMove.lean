import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Ordinary changes on the actually selected prepared fields -/

set_option autoImplicit false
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

theorem positive (i : Fin (d + 1)) (positive : (Y i).Positive) : (step.slots i).Positive := by
  intro sign ν neg
  have germ := (step.pulled i).2.2.2.2.2.2.2.2.2.1 sign ν
  let f : Germ (𝓝 b) ℂ := ((Y i).core.tree.array sign).coeff ν
  have zero : f = 0 := congrArg Subtype.val (positive sign ν neg)
  have representative : ((Quotient.out f : Space n → ℂ) : Germ (𝓝 b) ℂ) = 0 :=
    (Quotient.out_eq f).trans zero
  apply Subtype.ext
  exact germ.trans (Germ.coe_eq.mpr (M.ordinary_tends.eventually (Germ.coe_eq.mp representative)))

theorem ready (positive : (Y 0).Positive) : PreparedRawReady LaterWords step.slots :=
  ⟨step.prepared, step.positive 0 positive, step.compatible, step.domains⟩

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

/-- An old calculation provides the same chosen ordinary substitution when
its selected cores are also recorded by the prepared law.
Source: `04-calculus.tex:95–127,223–241,1107–1137`. -/
def of_fixed (ok : (M.calculate Y).isSome)
    (prepared : PreparedRecorded LaterWords ((M.slots Y ok 0).core) (fun i => (M.slots Y ok i).core))
    (clock : ℕ → ℕ) (strict : StrictMono clock)
    (along : RegimeAt (M.slots Y ok 0).core (M.sample k (B.point ∘ clock))) : PreparedMove LaterWords M Y B :=
  ⟨fun i => (M.slots Y ok i).core, prepared, (M.ready Y ok).2.2.1, (M.ready Y ok).2.2.2,
    ((M.calculate Y).get ok).property.2, clock, strict, along⟩

#print axioms PreparedMove.positive
#print axioms PreparedMove.scalarMap
#print axioms PreparedMove.of_fixed

end PreparedMove

end Hilbert16.CleanRoom.Move
