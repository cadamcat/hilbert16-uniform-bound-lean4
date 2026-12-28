import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorPlan
/-! # Original comparison thresholds after a restriction of starting times -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StartThreshold

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

theorem scale_eq {P Q : FreePath F}
    {U : Bool → Fin m → BandDetermination P} {V : Bool → Fin m → BandDetermination Q}
    (path : P = Q) (eq : HEq U V) (sign : Bool) (j l : Fin m) (z : ℂ) :
    (U sign j).scale l z = (V sign j).scale l z := by
  subst Q
  rw [eq_of_heq eq]

variable (A B : ControlledPacketTests F b R ℕ)
  {s a : ℕ → ℝ} (cut : ∀ q, PacketTestStartRestriction (A.test q) (B.test q) (s q) (a q))

include cut in
theorem growth : OrdinaryRoomGrowth B.test A.threshold := by
  obtain ⟨K,bound⟩ := A.ordinary_room_growth
  refine ⟨K,fun q sign j z hz _ ready => ?_⟩
  have inside := ((cut q).domains sign j) ▸ hz
  have eq := scale_eq (cut q).path (cut q).determination sign j j z
  rw [(cut q).path] at ready
  rw [(cut q).ordinary,eq,(cut q).path]
  exact bound q sign j z inside.1 ((A.test q).cut_le_re_of_mem_room inside.1) ready

/-- The later start cuts the bands on the left. Every original
threshold inequality remains a valid comparison on the remaining
path. Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77`. -/
def family (cut : ∀ q, PacketTestStartRestriction (A.test q) (B.test q) (s q) (a q)) :
    ControlledPacketTests F b R ℕ :=
  { B with
    threshold := A.threshold
    logarithm_comparisons := A.logarithm_comparisons
    speed_comparisons := A.speed_comparisons
    gap_comparisons := A.gap_comparisons
    speed_gap_comparisons := A.speed_gap_comparisons
    comparisons_diverge := fun q e he => by
      rw [(cut q).path]
      exact A.comparisons_diverge q e he
    ordinary_room_growth := growth A B cut }

theorem keeps (back : ExpressionsKept B A) :
    ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ B.threshold.comparisons, e.1 = t.1) →
    ∀ e ∈ H.comparisons, ∃ t ∈ (family A B cut).threshold.comparisons, e.1 = t.1 := by
  intro H listed e he
  obtain ⟨t,ht,eq⟩ := listed e he
  obtain ⟨u,hu,eq'⟩ := back t ht
  exact ⟨u,hu,eq.trans eq'⟩

#print axioms family

end Hilbert16.CleanRoom.StartThreshold
