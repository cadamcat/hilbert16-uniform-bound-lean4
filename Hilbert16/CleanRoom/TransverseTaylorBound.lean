import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TransverseTaylorUnit
/-! # The real bound for the relative Taylor correction

Check the rescaled difference along continuations of the solved
chart. Every further substitution satisfies the same transverse
equation. Its explicit multiplier is the transported ordinary
parameter or the constant sign of the promotion. The bound thus
holds on an ordinary neighborhood with the given free inputs.
Source: `04-calculus.tex:607–615`, `05-elimination.tex:264–281,295–317,345–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I E Z : Endpoint source}
  {γ : Space I.m} {v : StageWidth I} {power depth : ℕ}
  {slot : Fin (I.n + I.k)}

theorem transverse_taylor_bound (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source)
    (reg : v.Regular I) (hp : 0 < power)
    (moderate : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (monomialValue I.field v.exponent ∘ I.inputAt E h ∘ E.anchors.point))
    (equation :
      (∃ j : Fin Z.n, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x slot =
        v.current I (I.inputAt Z g x) ^ power * x (Fin.castAdd Z.k j)) ∨
      (∃ sign : Bool, ∀ x ∈ Z.field.core.realDomain, I.inputAt Z g x slot =
        v.current I (I.inputAt Z g x) ^ power * lateralSign sign))
    (hd : 0 < depth) :
    let f := monomialValue I.field γ
    PacketFormula.BoundedNear Z.anchors.point Z.b fun y =>
      let x := I.inputAt Z g y
      (reverseTaylor slot depth f x / f x - 1) /
        monomialValue I.field (halfExponent v.exponent) x := by
  intro f
  apply Z.bounded_of_suffix
  intro W tail
  let z := Z.inputAt W tail ∘ W.anchors.point
  let x := I.inputAt W (g.trans tail) ∘ W.anchors.point
  have inside (i) : z i ∈ Z.field.core.realDomain := tail.inside _ (W.anchors.admissible i)
  have read (i) : x i = I.inputAt Z g (z i) := congrFun (Endpoint.inputAt_trans g tail) _
  obtain ⟨u, a, limit, exactEq⟩ :
      ∃ (u : ℕ → ℝ) (a : ℝ), Tendsto u atTop (𝓝 a) ∧
        ∀ᶠ i in atTop, x i slot = v.current I (x i) ^ power * u i := by
    rcases equation with ⟨j, eq⟩ | ⟨sign, eq⟩
    · refine ⟨fun i => z i (Fin.castAdd Z.k j), Z.b j,
        tendsto_pi_nhds.mp tail.tracks_anchors.2.1 j, Eventually.of_forall fun i => ?_⟩
      rw [read]
      exact eq _ (inside i)
    · refine ⟨fun _ => lateralSign sign, lateralSign sign,
        tendsto_const_nhds, Eventually.of_forall fun i => ?_⟩
      rw [read]
      exact eq _ (inside i)
  have lim := h.transverse_taylor_limit (g.trans tail) calculus reg hp limit moderate exactEq hd
  have small := lim.abs
  rw [abs_zero] at small
  filter_upwards [small.eventually (ge_mem_nhds one_pos)] with i hi
  rw [Endpoint.inputAt_trans g tail] at hi
  exact hi

#print axioms transverse_taylor_bound

end Hilbert16.CleanRoom.Endpoint.Earlier
