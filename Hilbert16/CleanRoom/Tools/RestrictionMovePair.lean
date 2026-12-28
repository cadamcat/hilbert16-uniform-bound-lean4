import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAffineMove
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionFreeMaps
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Transport
/-! # The prescribed matching of actual ordinary moves -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D) {l l' : ℕ} {c : Space l} {c' : Space l'}
  (M : Move E.b c) (N : Move D.b c') (old : (M.calculate E.slots).isSome)
  (new : (N.calculate D.slots).isSome)
  (oldSamples : RegimeAt (M.slots E.slots old 0).core (M.sample E.k E.anchors.point))
  (newSamples : RegimeAt (N.slots D.slots new 0).core (N.sample D.k D.anchors.point))
  (ordinary : Fin l ↪ Fin l') (base : ∀ i, c' (ordinary i) = c i)

local notation "out" => p.moved M N old new oldSamples newSamples ordinary base

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matching ordinary instruction and the common first passive
block determine the two commuting projections. -/
theorem moved_map (passive : p.Passive) (after : (out).Passive)
    (action : p.step M.instruction N.instruction) :
    ∀ x, p.project (N.input D.k x) = M.input E.k ((out).project x) := by
  let ret := out
  change ret.Passive at after
  change ∀ x, p.project (N.input D.k x) = M.input E.k (ret.project x)
  rcases E with ⟨TE,ME,KE,NE,dE,GE,bE,YE,BE,HE⟩
  rcases D with ⟨TD,MD,KD,ND,dD,GD,bD,YD,BD,HD⟩
  cases M <;> cases N
  all_goals simp only [Retention.step,Move.instruction] at action
  all_goals try (simp at action)
  case affine.affine =>
    have ord : (ordinary : Fin NE → Fin ND) = p.ordinary := by
      funext i
      exact Fin.ext ((after.1 i).trans (passive.1 i).symm)
    have proj : ret.project (𝕜 := ℝ) = p.project := by
      rw [ret.project_select,p.project_select]
      change ⇑(select ordinary p.free) = ⇑(select p.ordinary p.free)
      rw [ord]
    intro x
    simp only [Move.input]
    rw [proj]
    exact p.project_affine action x
  case passive.passive =>
    rename_i qE rE uE convE qD rD uD convD
    obtain ⟨rN,r,⟨h₁,_⟩,h₂,_⟩ := action
    subst qE
    subst qD
    have le : NE ≤ ND := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    have ord : (ordinary : Fin (NE+rN) → Fin (ND+rN)) = passiveSigma p.ordinary rN :=
      passiveSigma_of_first p.ordinary ordinary le passive.1 after.1
    intro x
    rw [ret.project_select,p.project_select]
    change select p.ordinary p.free (passiveInputProjection ND rN KD x) =
      passiveInputProjection NE rN KE (select ordinary p.free x)
    rw [ord]
    exact select_passiveInput p.ordinary p.free x
  case section.section =>
    have le : l ≤ l' := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding ordinary
    have ord : (p.ordinary : Fin (l+1) → Fin (l'+1)) = passiveSigma ordinary 1 :=
      passiveSigma_of_first (a := l) (A := l') (q := 1) ordinary p.ordinary le after.1 passive.1
    intro x
    rw [ret.project_select,p.project_select]
    change select p.ordinary p.free (Move.insert l' KD x) =
      Move.insert l KE (select ordinary p.free x)
    rw [ord]
    exact select_insert_zero ordinary p.free x

#print axioms moved_map

end Hilbert16.CleanRoom.Retention
