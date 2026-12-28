import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
import Hilbert16.OrdinaryProducers.SectionPullback
/-! # A regime of the zero section

The points of a regime of the old core converge to the ordinary point, so their last ordinary
coordinate tends to zero: setting it to zero is a vanishing displacement. The displaced points are
eventually in the real room, since the ordinary room is open and the free inputs are kept. After a
shift of the regime they are admitted at every index, and a saturated flag of the old core on a
subsequence of them is a regime of the old core at points of the section. Read through the section,
these points with the same flag are a regime of the section core.
Source: `02-flags.tex:17–71,197–247`; `04-calculus.tex:1089–1105`; `05-elimination.tex:936–941`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionLaw

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}

/-! ### Shifts -/

theorem eventually_of_shift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ q in atTop, P (q + N)) : ∀ᶠ q in atTop, P q := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨M + N, fun q hq => ?_⟩
  have h' := hM (q - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h'

/-- A flag sequence from a later index on. -/
def _root_.Hilbert16.Blueprint.FlagSequence.shift (A : FlagSequence F) (N : ℕ) : FlagSequence F where
  scale q := A.scale (q + N)
  positive q i := A.positive (q + N) i
  diverges i := (A.diverges i).comp (tendsto_add_atTop_nat N)
  hierarchy i j h := (A.hierarchy i j h).comp (tendsto_add_atTop_nat N)
  background q := A.background (q + N)
  backgroundLimit := A.backgroundLimit
  background_converges := A.background_converges.comp (tendsto_add_atTop_nat N)
  exact_dependency q i h := A.exact_dependency (q + N) i h

theorem sameHeight_shift_iff {A : FlagSequence F} (N : ℕ) {i j : Fin m} :
    SameHeight (A.shift N) i j ↔ SameHeight A i j := by
  constructor
  · rintro ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩
    exact ⟨⟨N₁, eventually_of_shift N h₁⟩, ⟨N₂, eventually_of_shift N h₂⟩⟩
  · rintro ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩
    exact ⟨⟨N₁, (tendsto_add_atTop_nat N).eventually h₁⟩, ⟨N₂, (tendsto_add_atTop_nat N).eventually h₂⟩⟩

theorem saturated_shift {A : FlagSequence F} (h : Saturated A) (N : ℕ) : Saturated (A.shift N) := by
  obtain ⟨hsep, hcut⟩ := h
  refine ⟨fun i j hij => ?_, fun i j hi hj hs => ?_⟩
  · rcases hsep i j hij with hs | hs
    · exact Or.inl ((sameHeight_shift_iff N).mpr hs)
    · exact Or.inr fun N' => (tendsto_add_atTop_nat N).eventually (hs N')
  · obtain ⟨hlt, hlim⟩ := hcut i j hi hj ((sameHeight_shift_iff N).mp hs)
    exact ⟨hlt, hlim.comp (tendsto_add_atTop_nat N)⟩

/-- A regime from a later index on. -/
def _root_.Hilbert16.Blueprint.PacketRegimeWitness.shift {b : Space n} {C : PacketCore Tag F n b}
    (A : PacketRegimeWitness C) (N : ℕ) : PacketRegimeWitness C where
  point q := A.point (q + N)
  admissible q := A.admissible (q + N)
  ordinary_converges := A.ordinary_converges.comp (tendsto_add_atTop_nat N)
  flag := A.flag.shift N
  flag_saturated := saturated_shift A.flag_saturated N
  flag_scale q i := A.flag_scale (q + N) i
  flag_background q i := A.flag_background (q + N) i

/-! ### Points of the section -/

/-- The input without its last ordinary coordinate. -/
def dropLast (p : Space ((n + 1) + k)) : Space (n + k) :=
  fun i => Fin.addCases (fun j : Fin n => p (Fin.castAdd k j.castSucc)) (fun j : Fin k => p (Fin.natAdd (n + 1) j)) i

theorem section_dropLast_cast (p : Space ((n + 1) + k)) (j : Fin n) :
    sectionInputMap (dropLast p) (Fin.castAdd k j.castSucc) = p (Fin.castAdd k j.castSucc) := by
  simp [sectionInputMap_apply, sectionInputPoint, dropLast, Hilbert16.Blueprint.Elimination.sourceBlock]

theorem section_dropLast_last (p : Space ((n + 1) + k)) :
    sectionInputMap (n := n) (k := k) (dropLast p) (Fin.castAdd k (Fin.last n)) = 0 := by
  simp [sectionInputMap_apply, sectionInputPoint]

theorem section_dropLast_nat (p : Space ((n + 1) + k)) (j : Fin k) :
    sectionInputMap (dropLast p) (Fin.natAdd (n + 1) j) = p (Fin.natAdd (n + 1) j) := by
  simp [sectionInputMap_apply, sectionInputPoint, dropLast, Hilbert16.Blueprint.Elimination.unknownBlock]

theorem dropLast_cast (p : Space ((n + 1) + k)) (j : Fin n) :
    dropLast p (Fin.castAdd k j) = p (Fin.castAdd k j.castSucc) := by
  simp [dropLast]

variable {C : PacketCore Tag F (n + 1) 0}

/-- Setting the last ordinary coordinate to zero is a vanishing displacement along a regime. -/
theorem dropLast_close (A : PacketRegimeWitness C) :
    Tendsto (fun q => sectionInputMap (dropLast (A.point q)) - A.point q) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hord := tendsto_pi_nhds.mp A.ordinary_converges
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun c => ?_) j
    · have hl := (hord (Fin.last n)).neg
      simp only [Pi.zero_apply, neg_zero] at hl
      simpa [Pi.sub_apply, section_dropLast_last] using hl
    · simp [Pi.sub_apply, section_dropLast_cast]
  · simp [Pi.sub_apply, section_dropLast_nat]

/-- The displaced points of a regime are eventually in the real room. -/
theorem dropLast_eventually_mem (A : PacketRegimeWitness C) :
    ∀ᶠ q in atTop, sectionInputMap (dropLast (A.point q)) ∈ C.realDomain := by
  have hconv : Tendsto (fun q => fun j : Fin (n + 1) => sectionInputMap (dropLast (A.point q)) (Fin.castAdd k j))
      atTop (𝓝 (0 : Space (n + 1))) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    refine Fin.lastCases ?_ (fun c => ?_) j
    · simp only [section_dropLast_last, Pi.zero_apply]
      exact tendsto_const_nhds
    · simp only [section_dropLast_cast, Pi.zero_apply]
      have hc := (tendsto_pi_nhds.mp A.ordinary_converges) c.castSucc
      simpa using hc
  filter_upwards [hconv.eventually (C.ordinaryDomain_open.mem_nhds C.ordinary_contains)] with q hq
  refine (C.real_domain_product _).mpr ⟨hq, ?_⟩
  have hfree := ((C.real_domain_product _).mp (A.admissible q)).2
  have hsame : (fun j => sectionInputMap (dropLast (A.point q)) (Fin.natAdd (n + 1) j)) =
      fun j => A.point q (Fin.natAdd (n + 1) j) := funext fun j => section_dropLast_nat _ j
  rw [hsame]
  exact hfree

/-- A regime of the old core gives a regime of its zero section. -/
theorem sectionRegime (A : PacketRegimeWitness C) : Nonempty (PacketRegimeWitness (sectionCore (k := k) C)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (dropLast_eventually_mem A)
  let A' := A.shift N
  have hx : ∀ q, sectionInputMap (dropLast (A'.point q)) ∈ C.realDomain := fun q => hN (q + N) (by omega)
  have hclose : Tendsto (fun q => sectionInputMap (dropLast (A'.point q)) - A'.point q) atTop (𝓝 0) :=
    (dropLast_close A).comp (tendsto_add_atTop_nat N)
  obtain ⟨s, hs, W, hW⟩ := Hilbert16.EliminationCharts.packet_perturbation_regime A'
    (fun q => sectionInputMap (dropLast (A'.point q))) hx hclose
  let pt : ℕ → Space (n + k) := fun q => dropLast (A'.point (s q))
  have hpt : ∀ q, W.point q = sectionInputMap (pt q) := hW
  have adm : ∀ q, pt q ∈ (sectionCore (k := k) C).realDomain := fun q => by
    change sectionInputMap (pt q) ∈ C.realDomain
    rw [← hpt q]
    exact W.admissible q
  refine ⟨{
    point := pt
    admissible := adm
    ordinary_converges := ?_
    flag := W.flag
    flag_saturated := W.flag_saturated
    flag_scale := fun q i => ?_
    flag_background := fun q i => ?_ }⟩
  · have hord := A'.ordinary_converges.comp hs.tendsto_atTop
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hj := (tendsto_pi_nhds.mp hord) j.castSucc
    simpa [pt, Function.comp_def, dropLast_cast] using hj
  · rw [W.flag_scale q i, ← C.realScale_identity (W.point q) (W.admissible q) i,
      ← (sectionCore (k := k) C).realScale_identity (pt q) (adm q) i, hpt q]
    rfl
  · rw [W.flag_background q i, C.realBackground_identity (W.point q) (W.admissible q) i,
      (sectionCore (k := k) C).realBackground_identity (pt q) (adm q) i, hpt q]
    rfl

#print axioms saturated_shift
#print axioms dropLast_close
#print axioms sectionRegime

end Hilbert16.CleanRoom.SectionLaw
