import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparisonThin
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessSolve
/-! # The transverse equation at an affine step and a solved graph

A retained affine change fixes the extra coordinate. A regular solve
uses the trailing unknowns and carries that same coordinate unchanged.
The paired solve provides the displacement bound on earlier inputs.
Source: `05-elimination.tex:254–269,319–332,345–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {u : ℝ} {pw : ℕ} {ρ : ℕ → ℝ} {dim : I.k = O.k}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}

theorem thinAt.affine {Z : Fin (d + 1) → RealPacketField Tag G N c}
    {B : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z B) {h : I.Earlier H.endpoint}
    (thin : R.thinAt dim h time u ρ pw)
    {c' : Space N} {Z' : Fin (d + 1) → RealPacketField Tag G N c'}
    {B' : PacketRegimeWitness (Z' 0).core} (H' : StageHistory source Z' B')
    (S : Segment H.endpoint H.endpoint H'.endpoint)
    {l : ℕ} {a a' : Space l} {A : Space l ≃L[ℝ] Space l} {A' : Space N ≃L[ℝ] Space N}
    {σ : Fin l ↪ Fin N} (lift : RetainedAffine σ a a' A c c' A')
    (order : ∀ i, (σ i).val = 1 + i.val) (step : S.changes = [.affine c c' A'])
    (idx : H.endpoint.indexAt H'.endpoint S.earlier = id)
    (read : H.endpoint.inputAt H'.endpoint S.earlier = affinePacketInput K c c' A')
    (kept : H.endpoint.AnchorsKept H'.endpoint S.earlier)
    (pos : ∀ᶠ i in atTop, 0 < (ρ ∘ I.indexAt H.endpoint h) i) :
    R.thinAt dim (h.trans S.earlier) time u ρ pw := by
  have ins : H'.endpoint.instructions = H.endpoint.instructions ++ [.affine c c' A'] := by
    rw [← S.expands, step]
    rfl
  have move := thin.extend_kept S.earlier kept ins pos
  rw [idx, Function.comp_id] at move
  refine move fun j first => ⟨j, rfl, fun x => ?_⟩
  rw [read]
  exact lift.fixed_first order first x

theorem thinAt.solve {q : ℕ} {v : Space q}
    {Z : Fin (d + 1) → RealPacketField Tag G (N + q) (Fin.append c v)}
    {B : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z B) {h : I.Earlier H.endpoint}
    (thin : R.thinAt dim h time u ρ pw) (pos : 0 < N)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Z idx)
    (ok : (Stage.solveWithRaws Z B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Z B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (move : let W := (H.implicit idx reg ok s strict along).endpoint
      let tail := H.implicit_earlier idx reg ok s strict along
      O.StableThrough H.endpoint (fun j => Fin.cast dim (R.retention.free j))
        (ρ ∘ I.indexAt H.endpoint h) pw →
      O.StableThrough W (fun j => Fin.cast dim (R.retention.free j))
        (ρ ∘ I.indexAt W (h.trans tail)) pw) :
    R.thinAt dim (h.trans (H.implicit_earlier idx reg ok s strict along)) (time ∘ s) u ρ pw := by
  obtain ⟨prior, stable, j, eq⟩ := thin
  let l : Fin N := ⟨0, pos⟩
  have same : j = Fin.castAdd q l := Fin.ext eq.1
  subst j
  exact ⟨prior.trans (H.implicit_earlier idx reg ok s strict along), move stable, l, eq.solve H idx reg ok s strict along⟩

#print axioms thinAt.affine
#print axioms thinAt.solve

end Hilbert16.CleanRoom.LiftRequest
