import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # A single ordinary room for all requested independent derivative words -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {n k : ℕ}

/-- Intersect only the finitely many balls of the current
derivative request. The resulting radius is uniform on the
chosen free tail.
Source: `04-calculus.tex:197–205,223–241`, `05-elimination.tex:452–474`. -/
theorem simultaneous_bounds {ι : Type} [Fintype ι] [Nonempty ι]
    (x : ℕ → Space (n+k)) (b : Space n) (v : ι → Space (n+k) → ℝ)
    (bounds : ∀ i, PacketFormula.BoundedNear x b (v i)) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ᶠ a in atTop, ∀ t ∈ ball b r, ∀ i,
      |v i (Fin.append t (packetFreeInput (x a)))| ≤ M := by
  classical
  unfold PacketFormula.BoundedNear at bounds
  choose r M hr hM pay using bounds
  have full : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  refine ⟨Finset.univ.inf' full r, ∑ i, M i,
    (Finset.lt_inf'_iff full).mpr fun i _ => hr i,
    Finset.sum_pos (fun i _ => hM i) full,?_⟩
  filter_upwards [Filter.eventually_all.mpr pay] with a ha t ht i
  exact (ha i t (ball_subset_ball (Finset.inf'_le r (Finset.mem_univ i)) ht)).trans
    (Finset.single_le_sum (f := M) (fun j _ => (hM j).le) (Finset.mem_univ i))

namespace StageHistory

variable {T : Type} {m d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include pos in
theorem words_on_ball (order : ℕ) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ t ∈ ball c r,
      let x := Fin.append t (packetFreeInput (B.point a))
      x ∈ ((H.packet f).get ok).core.realDomain ∧
        ∀ w : List (Fin (N+K)), w.length ≤ order → |ambientJet w (H.value f) x| ≤ D := by
  let I := Σ l : Fin (order+1), Fin l.val → Fin (N+K)
  let v := fun i : I => ambientJet (List.ofFn i.2) (H.value f)
  have nonempty : Nonempty I := ⟨⟨⟨0,by omega⟩,Fin.elim0⟩⟩
  obtain ⟨r,D,hr,hD,bounds⟩ := simultaneous_bounds B.point c v
    (fun i => H.jet_bounded f ok pos (List.ofFn i.2))
  have sub := (H.packet_result f (Option.some_get ok).symm).1
  obtain ⟨s,hs,room⟩ := ordinary_box B
    (fun x => x ∈ ((H.packet f).get ok).core.realDomain)
    (fun W => packetRestriction_eventually_mem_regime sub W (PacketRequest.nonempty M N K c).some)
  refine ⟨min r s,D,lt_min hr hs,hD,?_⟩
  filter_upwards [bounds,room] with a ha available t ht
  refine ⟨available t (ball_subset_ball (min_le_right _ _) ht),?_⟩
  intro w hw
  have hit := ha t (ball_subset_ball (min_le_left _ _) ht)
    ⟨⟨w.length,by omega⟩,w.get⟩
  simpa only [v,List.ofFn_get] using hit

#print axioms words_on_ball

end StageHistory
end Hilbert16.CleanRoom
