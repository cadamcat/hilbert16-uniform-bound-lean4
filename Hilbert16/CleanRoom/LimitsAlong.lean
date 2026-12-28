import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCompare
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.LimitsAdmissible
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RealInputs
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionFormula
import Hilbert16.CleanRoom.RegionInside
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.RegionSelect
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Limits of stored formulas along the anchors of a later chart

A later chart reads the common inputs of an earlier one. Its anchors,
read through the selection, run along a subsequence of the earlier
anchors, and its frozen power balls are carried into the frozen power
balls of the earlier chart. So the limits of the analytic arguments of a
well-formed earlier formula hold along the subsequence. Read through the
selection, those arguments stay near their limits on the later regions.
Source: `05-elimination.tex:319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

section Select

variable {n n' k k' k₀ : ℕ} {σ : Fin n → Fin n'} {τF : Fin k → Fin k'}

/-- The selection of coordinates moves no two points further apart. -/
theorem dist_select_le (x y : Space (n' + k')) :
    dist (select σ τF x) (select σ τF y) ≤ dist x y :=
  (dist_pi_le_iff dist_nonneg).2 fun l => by
    simp only [select, coordinateSelector_apply]
    exact dist_le_pi_dist x y _

/-- The selection carries frozen points about one anchor to frozen points
about its selection. -/
theorem select_frozenSlice (freeJ : Fin k₀ → Fin k) (freeW : Fin k₀ → Fin k')
    (hfree : ∀ j, τF (freeJ j) = freeW j) {a : ℕ → Space (n' + k')} {a' : ℕ → Space (n + k)}
    {i : ℕ} (anchor : select σ τF (a i) = a' i) {x : Space (n' + k')}
    (hx : x ∈ frozenSlice freeW a i) : select σ τF x ∈ frozenSlice freeJ a' i := by
  intro j
  rw [← anchor, select_free, select_free, hfree j]
  exact hx j

variable {a : ℕ → Space (n' + k')} {ρ : ℕ → ℝ} {power : ℕ} {a' : ℕ → Space (n + k)}

/-- The selection takes the frozen power balls about the later anchors
into those about their selections. -/
theorem MapsRegions.select_frozen (freeJ : Fin k₀ → Fin k) (freeW : Fin k₀ → Fin k')
    (hfree : ∀ j, τF (freeJ j) = freeW j) (anchor : ∀ᶠ i in atTop, select σ τF (a i) = a' i) :
    MapsRegions a ρ power (frozenSlice freeW a) a' power (frozenSlice freeJ a')
      (fun _ => select σ τF) := by
  intro c' hc'
  refine ⟨c', hc', ?_⟩
  filter_upwards [anchor] with i hi x hx
  refine ⟨?_, select_frozenSlice freeJ freeW hfree hi hx.2⟩
  rw [mem_ball, ← hi]
  exact lt_of_le_of_lt (dist_select_le x (a i)) hx.1

/-- A room of the later chart in the preimage of a set under the
selection is a room of that set about the selected anchors. -/
theorem RoomIn.of_select (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    (freeJ : Fin k₀ → Fin k) (freeW : Fin k₀ → Fin k') (hfree : ∀ j, τF (freeJ j) = freeW j)
    (anchor : ∀ᶠ i in atTop, select σ τF (a i) = a' i) {S : Set (Space (n + k))}
    (room : RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' S)) :
    RoomIn a' ρ power (frozenSlice freeJ a') S := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, anchor] with i hi ha z hz
  have inj := selectIndex_injective hσ hτ
  let x : Space (n' + k') := Function.extend (selectIndex σ τF) z (a i)
  have hx : ∀ l, x (selectIndex σ τF l) = z l := fun l => inj.extend_apply z (a i) l
  have hsel : select σ τF x = z := funext fun l => by
    simp only [select, coordinateSelector_apply]
    exact hx l
  have hzb : dist z (a' i) < c * ρ i ^ power := hz.1
  have pos : 0 < c * ρ i ^ power := lt_of_le_of_lt dist_nonneg hzb
  have mem : x ∈ region a ρ power (frozenSlice freeW a) c i := by
    refine ⟨?_, fun j => ?_⟩
    · rw [mem_ball, dist_pi_lt_iff pos]
      intro q
      by_cases hq : ∃ l, selectIndex σ τF l = q
      · obtain ⟨l, rfl⟩ := hq
        rw [hx l]
        have e : a i (selectIndex σ τF l) = a' i l := by
          rw [← ha]
          rfl
        rw [e]
        exact lt_of_le_of_lt (dist_le_pi_dist z (a' i) l) hzb
      · have e : x q = a i q := Function.extend_apply' z (a i) q hq
        rw [e, dist_self]
        exact pos
    · have idx : Fin.natAdd n' (freeW j) = selectIndex σ τF (Fin.natAdd n (freeJ j)) := by
        simp only [selectIndex, Fin.addCases_right, hfree j]
      rw [idx, hx, hz.2 j, ← ha]
      rfl
  have hS := hi mem
  simp only [mem_preimage, hsel] at hS
  exact hS

end Select

section Along

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A room about a subsequence of the anchors of a packet is a room in
every restriction. -/
theorem RoomIn.of_restriction_along {C D : PacketCore T F n b} (R : PacketRestriction C D)
    (A : PacketRegimeWitness C) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {ρ : ℕ → ℝ}
    {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn (A.point ∘ s) ρ power slice C.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn (A.point ∘ s) ρ power slice D.realDomain := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨r, hr, box⟩ := room_of_restriction R A 1
  have hc' : 0 < min c (min (r / 2) 1) := lt_min hc (lt_min (half_pos hr) one_pos)
  refine ⟨min c (min (r / 2) 1), hc', ?_⟩
  filter_upwards [ev, hs.eventually box, hs.eventually (ordinary_near_of_anchor A hr), unit]
    with i hi hb ho hu z hz
  have hpow : ρ i ^ power ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hpow0 : 0 ≤ ρ i ^ power := pow_nonneg hu.1 _
  have inC : z ∈ C.realDomain := hi (mem_region_of_le hpow0 (min_le_left _ _) hz)
  have hd : dist z (A.point (s i)) < min (r / 2) 1 := by
    have h₀ := Metric.mem_ball.mp hz.1
    calc dist z (A.point (s i)) < min c (min (r / 2) 1) * ρ i ^ power := h₀
      _ ≤ min c (min (r / 2) 1) := mul_le_of_le_one_right hc'.le hpow
      _ ≤ min (r / 2) 1 := min_le_right _ _
  refine hb z inC (ho z (lt_of_lt_of_le hd (min_le_left _ _))) fun j => ?_
  exact (abs_free_le z _ j).trans (lt_of_lt_of_le hd (min_le_right _ _)).le

end Along

namespace StageHistory

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

/-- A positive formula grows with no loss on cut balls about a
subsequence of the anchors inside its room. -/
theorem growIn_value_along (H : StageHistory source Y B) (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (order : ℕ) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {ρ : ℕ → ℝ} {power : ℕ}
    (lim : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (slice : ℕ → Set (Space (N + K)))
    (room : RoomIn (B.point ∘ s) ρ power slice ((H.packet f).get ok).core.realDomain) :
    GrowIn (B.point ∘ s) ρ power slice order 0 (fun _ => H.value f) := by
  obtain ⟨c₀, hc₀, hroom⟩ := room
  obtain ⟨r, D, hr, hD, near⟩ := H.jets_near f ok pos order 1
  let c' := min c₀ (min 1 (r / 2))
  have hc' : 0 < c' := lt_min hc₀ (lt_min one_pos (by positivity))
  refine ⟨c', D, hc', hD, ?_⟩
  have ord : ∀ᶠ a in atTop, ∀ j, dist (B.point (s a) (Fin.castAdd K j)) (c j) < r / 2 := by
    have conv := B.ordinary_converges.comp hs
    rw [tendsto_pi_nhds] at conv
    exact Filter.eventually_all.mpr fun j =>
      (Metric.tendsto_nhds.mp (conv j)) (r / 2) (by positivity)
  have unit : ∀ᶠ a in atTop, ρ a ≤ 1 := lim.eventually (ge_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [hs.eventually near, hroom, ord, unit, positive] with a hnear hroom' hord hunit hρ
    x hx
  have hρp : ρ a ^ power ≤ 1 := pow_le_one₀ hρ.le hunit
  have hdist : dist x (B.point (s a)) < c' * ρ a ^ power := hx.1
  have hc'le : c' * ρ a ^ power ≤ c' := mul_le_of_le_one_right hc'.le hρp
  have coord : ∀ i, dist (x i) (B.point (s a) i) < c' := fun i =>
    lt_of_le_of_lt (dist_le_pi_dist x (B.point (s a)) i) (lt_of_lt_of_le hdist hc'le)
  have inRoom : x ∈ ((H.packet f).get ok).core.realDomain :=
    hroom' ⟨ball_sub_of_le (pow_nonneg hρ.le _) (min_le_left _ _) hx.1, hx.2⟩
  have ordNear : ∀ j, dist (x (Fin.castAdd K j)) (c j) < r := by
    intro j
    have h1 : c' ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc dist (x (Fin.castAdd K j)) (c j)
        ≤ dist (x (Fin.castAdd K j)) (B.point (s a) (Fin.castAdd K j)) +
            dist (B.point (s a) (Fin.castAdd K j)) (c j) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add (lt_of_lt_of_le (coord _) h1) (hord j)
      _ = r := by ring
  have freeNear : ∀ i, |x (Fin.natAdd N i) - B.point (s a) (Fin.natAdd N i)| ≤ 1 := by
    intro i
    have e := coord (Fin.natAdd N i)
    rw [Real.dist_eq] at e
    have h1 : c' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨(H.analytic_on_room f ok x inRoom).contDiffAt, fun j hj => ?_⟩
  rw [pow_zero, mul_one]
  exact hnear x inRoom ordNear freeNear j hj

/-- The analytic arguments of a well-formed formula converge along a
subsequence of the anchors to real points of their domains and grow with
no loss on the rooms about the subsequence. -/
theorem limitsIn_along_of_wellFormed (H : StageHistory source Y B)
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (N + K))}
    (lim : Tendsto ρ atTop (𝓝 0)) (positive : ∀ᶠ a in atTop, 0 < ρ a)
    (unit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1)
    (room : RoomIn (B.point ∘ s) ρ power slice (Y 0).core.realDomain) :
    ∀ f : PacketFormula (d + 1) N M K, Stage.wellFormed Y B f →
      PacketFormula.LimitsIn (B.point ∘ s) ρ power slice (fun _ i => (Y i).value)
        (fun _ => (Y 0).scale) f
  | .base _, _ => trivial
  | .ordinary _, _ => trivial
  | .const _, _ => trivial
  | .monomial _, _ => trivial
  | .add f g, h => ⟨limitsIn_along_of_wellFormed H closure hs lim positive unit room f h.1,
      limitsIn_along_of_wellFormed H closure hs lim positive unit room g h.2⟩
  | .mul f g, h => ⟨limitsIn_along_of_wellFormed H closure hs lim positive unit room f h.1,
      limitsIn_along_of_wellFormed H closure hs lim positive unit room g h.2⟩
  | .deriv _ f, h => limitsIn_along_of_wellFormed H closure hs lim positive unit room f h
  | .freeDeriv _ f, h => limitsIn_along_of_wellFormed H closure hs lim positive unit room f h
  | .analytic s' G U args, ⟨hU, hG, _, hargs, bounded, z, hz, hlim⟩ => by
    obtain ⟨hre, hv⟩ := real_limit hlim
    refine ⟨fun l => limitsIn_along_of_wellFormed H closure hs lim positive unit room (args l)
      (hargs l), hU, hG, fun l => (z l).re, ?_, hv.comp hs, fun l => ?_⟩
    · show (fun l => (((z l).re : ℝ) : ℂ)) ∈ U
      rw [hre]
      exact hz
    · obtain ⟨ok, result, -⟩ := closure (args l) (hargs l)
      have pos := result.2.2.2 (bounded l)
      have roomf := RoomIn.of_restriction_along result.1 B hs room unit
      exact H.growIn_value_along (args l) ok pos 1 hs lim positive slice roomf

variable {n' k' k₀ : ℕ} {σ : Fin N → Fin n'} {τF : Fin K → Fin k'}

/-- Read through a selection of the common inputs of a later chart whose
anchors select a subsequence of the anchors, a well-formed formula stays
inside the domains of its analytic operations on small frozen regions. -/
theorem insideIn_select_of_wellFormed (H : StageHistory source Y B)
    (closure : ∀ g : PacketFormula (d + 1) N M K, Stage.wellFormed Y B g → H.Formed g)
    (hσ : Function.Injective σ) (hτ : Function.Injective τF)
    (freeJ : Fin k₀ → Fin K) (freeW : Fin k₀ → Fin k') (hfree : ∀ j, τF (freeJ j) = freeW j)
    {a : ℕ → Space (n' + k')} {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (anchor : ∀ᶠ i in atTop, select σ τF (a i) = B.point (s i))
    {ρ : ℕ → ℝ} {power : ℕ} (one : 1 ≤ power)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn a ρ power (frozenSlice freeW a) (select σ τF ⁻¹' (Y 0).core.realDomain))
    (f : PacketFormula (d + 1) N M K) (wf : Stage.wellFormed Y B f) :
    PacketFormula.InsideIn a ρ power (frozenSlice freeW a)
      (fun _ i => (Y i).value ∘ select σ τF) (fun _ => (Y 0).scale ∘ select σ τF)
      (f.map id σ τF id) := by
  have positive : ∀ᶠ i in atTop, 0 < ρ i := unit.mono fun _ h => h.1
  have unit' : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1 := unit.mono fun _ h => ⟨h.1.le, h.2⟩
  have roomJ : RoomIn (B.point ∘ s) ρ power (frozenSlice freeJ (B.point ∘ s))
      (Y 0).core.realDomain :=
    RoomIn.of_select hσ hτ freeJ freeW hfree anchor room
  have limJ := limitsIn_along_of_wellFormed H closure hs lim positive unit' roomJ f wf
  have maps := MapsRegions.select_frozen (ρ := ρ) (power := power) freeJ freeW hfree anchor
  have limW := PacketFormula.LimitsIn.select hσ hτ anchor maps unit f limJ
  exact PacketFormula.InsideIn.of_limitsIn (frozenSlice_convex freeW a)
    (Eventually.of_forall fun i => frozenSlice_anchor freeW a i) one lim unit _ limW

end StageHistory

#print axioms dist_select_le
#print axioms select_frozenSlice
#print axioms MapsRegions.select_frozen
#print axioms RoomIn.of_select
#print axioms RoomIn.of_restriction_along
#print axioms StageHistory.growIn_value_along
#print axioms StageHistory.limitsIn_along_of_wellFormed
#print axioms StageHistory.insideIn_select_of_wellFormed

end Hilbert16.CleanRoom
