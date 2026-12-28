import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.SelectAdjustment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary germ on the projected independent inputs

Select a sequence of the projected free coordinates forming
a regime on the preceding chart. The calculated positive
scalar has the same ordinary limit with those free coordinates.
The ordinary arguments can vary on one fixed neighborhood.
Source: `04-calculus.tex:561–586,607–615`,
`05-elimination.tex:264–281,319–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {B : PacketRegimeWitness C}
  {P : RealPacketField T F n b} {x : ℕ → Space (n + k)} {s : ℕ → ℕ}
  {v : Space (n + k) → ℝ}

theorem Tracks.selected_inputs (track : Tracks B.point b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ C.realDomain) :
    ∃ (u : ℕ → ℕ) (W : PacketRegimeWitness C), StrictMono u ∧ W.point = x ∘ u := by
  obtain ⟨t, ht, strict⟩ := strictMono_subseq_of_tendsto_atTop track.1
  have large := ht.tendsto_atTop
  have after : Tracks (reindex B (s ∘ t) strict).point b (x ∘ t) id :=
    ⟨tendsto_id, track.2.1.comp large, fun ε he => large.eventually (track.2.2 ε he)⟩
  obtain ⟨u, hu, ⟨W, point⟩, _⟩ := after.select_regime (large.eventually inside)
    (Eventually.of_forall fun _ => True.intro)
  exact ⟨t ∘ u, W, ht.comp hu, point⟩

variable {d : ℕ} {X : Fin (d + 1) → PacketCore T F n b}

theorem Result.pointwise_limit {B : PacketRegimeWitness (X 0)}
    (result : Result X B v P) (limit : OrdinaryPacketLimit P) :
    ∀ᶠ t in 𝓝 b, Tendsto (fun i => v (Fin.append t (packetFreeInput (B.point i))))
      atTop (𝓝 (limit.value t)) := by
  obtain ⟨r, hr, uniform⟩ := result.uniform_on_anchors limit
  filter_upwards [ball_mem_nhds b hr] with t ht
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  exact (uniform ε positive).mono fun _ h => by simpa only [Real.dist_eq] using h _ ht

theorem Result.projected_limit {B : PacketRegimeWitness (X 0)} (result : Result X B v P) (pos : P.Positive)
    (limit : OrdinaryPacketLimit P) (track : Tracks B.point b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ (X 0).realDomain) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᶠ t in 𝓝 b, Tendsto (fun i => v (Fin.append t (packetFreeInput (x (u i)))))
        atTop (𝓝 (limit.value t)) := by
  obtain ⟨u, W, hu, hit⟩ := track.selected_inputs inside
  have valid : Result X W v P := ⟨result.1, result.2.1, result.2.2.1, fun _ => pos⟩
  refine ⟨u, hu, ?_⟩
  have current := valid.pointwise_limit limit
  rw [hit] at current
  exact current

#print axioms Tracks.selected_inputs
#print axioms Result.pointwise_limit
#print axioms Result.projected_limit

end Hilbert16.CleanRoom
