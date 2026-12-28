import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationNumerics.MonomialTools
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inserted rows determine the new scales

Use the old scales and the free inputs at the reference point.
Each remaining row is then determined by the common ordinary
background and the later scales in the triangular relation.
Source: `02-flags.tex:25–49,120–130`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open Hilbert16.EliminationCharts

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I}
  {K : PacketCore U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}

theorem primitiveRows.added {size : R.extension.ordinaryCount - I.n ≤ R.extension.ordinaryCount}
    (rows : R.primitiveRows K size) : Refinement.Added R.extension K := by
  intro i fresh dep
  obtain ⟨f,_,values,g,an,agree,real,formal⟩ := rows i fresh dep
  obtain ⟨D,inside,op,base⟩ := mem_nhds_iff.mp (values.and agree)
  refine ⟨g, an, D, op, base, ?_, real, formal⟩
  intro y hy hu
  have eq := (inside hu).1 (packetFreeInput y)
  have joined : Fin.append (packetOrdinaryInput (n := R.extension.ordinaryCount)
      (k := R.extension.scaleCount) y) (packetFreeInput y) = y := Fin.append_castAdd_natAdd
  rw [joined] at eq
  exact (eq hy).trans (inside hu).2.symm

theorem added_scales {u : ℕ → ℕ} (mono : StrictMono u) (B : PacketRegimeWitness K)
    (added : R.addedRows K)
    (point : ∀ a, B.point a = Refinement.point R.extension (u a))
    (old : ∀ᶠ a in atTop, ∀ i, B.flag.scale a (R.extension.oldNode i) =
      R.extension.flag.sequence.scale (u a) (R.extension.oldNode i)) :
    ∀ᶠ a in atTop, B.flag.scale a = R.extension.flag.sequence.scale (u a) := by
  let S := R.extension
  have bg : ∀ᶠ a in atTop, ∀ i : Fin S.scaleCount, i ∉ range S.oldNode →
      i ∉ range S.signature.freeNode →
      B.flag.background a i = S.flag.sequence.background (u a) i := by
    refine eventually_all.mpr fun i => ?_
    by_cases fresh : i ∈ range S.oldNode
    · exact Eventually.of_forall fun _ h => (h fresh).elim
    by_cases dep : i ∈ range S.signature.freeNode
    · exact Eventually.of_forall fun _ _ h => (h dep).elim
    obtain ⟨g,_,D,op,base,flag,real⟩ := added i fresh dep
    filter_upwards [(S.flag.ordinary_converges.comp mono.tendsto_atTop).eventually
      (op.mem_nhds base), real B] with a ha read _ _
    have input : packetOrdinaryInput (n := S.ordinaryCount) (k := S.freeCount)
        (B.point a) = S.flag.ordinary (u a) := by
      rw [point]
      exact funext fun j => Fin.append_left (S.flag.ordinary (u a))
        (fun l => S.flag.sequence.scale (u a) (S.signature.freeNode l)) j
    have atFlag : packetOrdinaryInput (n := S.ordinaryCount) (k := S.scaleCount)
        (Fin.append (S.flag.ordinary (u a)) (S.flag.sequence.scale (u a))) =
        S.flag.ordinary (u a) := funext fun j => Fin.append_left _ _ j
    have value := flag _ (S.flag.selected_inside (u a)) (atFlag.symm ▸ ha)
    rw [atFlag] at value
    rw [B.flag_background, K.realBackground_identity, Complex.ofReal_re, read,
      input, S.flag.background_identity _ _ dep, value]
  filter_upwards [old,bg] with a agree same
  funext i
  suffices ∀ l : Fin S.scaleCount, i ≤ l →
      B.flag.scale a l = S.flag.sequence.scale (u a) l from this i le_rfl
  apply downward_induction i (fun l => B.flag.scale a l = S.flag.sequence.scale (u a) l)
  intro l _ ih
  by_cases kept : l ∈ range S.oldNode
  · obtain ⟨j,rfl⟩ := kept
    exact agree j
  by_cases free : l ∈ range S.signature.freeNode
  · obtain ⟨j,rfl⟩ := free
    rw [B.flag_scale, packet_real_free_scale, point]
    exact Fin.append_right _ _ _
  apply Real.log_injOn_pos (B.flag.positive a l) (S.flag.sequence.positive _ _)
  rw [B.flag.exact_dependency _ _ free, S.flag.sequence.exact_dependency _ _ free,
    same l kept free]
  refine congrArg (· + S.flag.sequence.background (u a) l) (Finset.sum_congr rfl fun j _ => ?_)
  rcases le_or_gt j l with le | lt
  · rw [S.signature.triangular l j le,zero_mul,zero_mul]
  · rw [ih j lt]

#print axioms primitiveRows.added
#print axioms added_scales

end Hilbert16.CleanRoom.FloorPlan
