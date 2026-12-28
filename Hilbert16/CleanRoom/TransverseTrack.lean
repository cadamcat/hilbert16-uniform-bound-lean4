import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictJets
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransverseFixed
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse fixed point at a transported hit

All points of the transverse segment have the same free coordinates.
The small derivative bound for a strict positive expression holds
there also when the added free coordinates track the original anchors
with vanishing displacements.
Source: `05-elimination.tex:120–135,233–245,264–281,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

theorem StageHistory.transverse_tracking (f : PacketFormula (d + 1) N M K)
    (ok : (H.packet f).isSome) (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    {u : ℝ} {v : ℕ → ℝ} (limit : Tendsto v atTop (𝓝 u)) (w : Fin N) (center : c w = 0)
    {t : ℕ → Space (N + K)} {σ : ℕ → ℕ} (h : Tracks B.point c t σ)
    (inside : ∀ᶠ i in atTop, t i ∈ (Y 0).core.realDomain)
    (fixed : ∀ᶠ i in atTop, t i (Fin.castAdd K w) = H.value f (t i) * v i) :
    ∀ᶠ i in atTop, |t i (Fin.castAdd K w)| ≤ 2 * |v i| *
      |H.value f (transverseCenter (Fin.castAdd K w) (t i))| := by
  let ε := 1 / (2 * (|u| + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have small : ∀ᶠ i in atTop, ε * |v i| ≤ 1 / 2 := by
    filter_upwards [limit.abs.eventually (gt_mem_nhds (lt_add_one |u|))] with i hi
    refine (mul_le_mul_of_nonneg_left (le_of_lt hi) hε.le).trans_eq ?_
    unfold ε
    field_simp
  have st : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν :=
    fun sign ν ne => not_le.mp fun le => ne (strict sign ν le)
  obtain ⟨jetCut, r, hr, deriv⟩ :=
    H.jets_small_on_field f ok strict.positive st [Fin.castAdd K w] 1 ε hε
  obtain ⟨r₁, hr₁, room₁⟩ :=
    room_of_restriction jetCut B 1
  obtain ⟨r₀, hr₀, room₀⟩ :=
    room_of_restriction (H.packet_result f (Option.some_get ok).symm).1 B 1
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp
    (Y 0).core.ordinaryDomain_open c (Y 0).core.ordinary_contains
  let R := min (min r δ) (min r₀ r₁)
  have hR : 0 < R := lt_min (lt_min hr hδ) (lt_min hr₀ hr₁)
  filter_upwards [inside, fixed, h.1.eventually deriv, h.1.eventually room₀, h.1.eventually room₁,
    h.2.2 1 one_pos, h.near hR, small] with i hi eq bound dom₀ dom₁ free near contracted
  have ord := (near (t i) (by simpa using half_pos hR)).1
  let j := Fin.castAdd K w
  let z (x : ℝ) := Function.update (t i) j x
  have zFree (x : ℝ) (l : Fin K) : z x (Fin.natAdd N l) = t i (Fin.natAdd N l) := by
    have ne : Fin.natAdd N l ≠ j := by
      intro e
      have := congrArg Fin.val e
      simp only [j, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    exact Function.update_of_ne ne _ _
  have segment (x : ℝ) (hx : x ∈ uIcc 0 (t i j)) :
      z x ∈ ((H.packet f).get ok).core.realDomain ∧
        |fderiv ℝ (H.value f) (z x) (Pi.single j 1)| ≤ ε := by
    have ord' (l : Fin N) : dist (z x (Fin.castAdd K l)) (c l) < R := by
      by_cases hl : l = w
      · subst l
        have le : |x| ≤ |t i j| := by simpa using abs_sub_left_of_mem_uIcc hx
        have hw := ord w
        rw [Real.dist_eq, center, sub_zero] at hw
        simpa only [Real.dist_eq, center, sub_zero, z, j, Function.update_self] using le.trans_lt hw
      · have ne : Fin.castAdd K l ≠ j := fun e => hl (Fin.castAdd_injective _ _ e)
        simp only [z, Function.update_of_ne ne]
        exact ord l
    have inRoom : z x ∈ (Y 0).core.realDomain := by
      refine ((Y 0).core.real_domain_product _).mpr ⟨sub ?_, ?_⟩
      · rw [mem_ball, dist_pi_lt_iff hδ]
        exact fun l => (ord' l).trans_le ((min_le_left _ _).trans (min_le_right _ _))
      · simp only [zFree]
        exact (((Y 0).core.real_domain_product _).mp hi).2
    have close (l : Fin K) :
        |z x (Fin.natAdd N l) - B.point (σ i) (Fin.natAdd N l)| ≤ 1 := by
      rw [zFree]
      exact (free l).le
    have mem := dom₁ _ inRoom
      (fun l => (ord' l).trans_le ((min_le_right _ _).trans (min_le_right _ _))) close
    exact ⟨dom₀ _ inRoom (fun l => (ord' l).trans_le ((min_le_right _ _).trans
      (min_le_left _ _))) close, bound _ mem
      (fun l => (ord' l).trans_le ((min_le_left _ _).trans (min_le_left _ _))) close⟩
  exact abs_fixed_le (φ := fun x => H.value f (z x))
    (φ' := fun x => fderiv ℝ (H.value f) (z x) (Pi.single j 1)) (t := t i j)
    (fun x hx => (H.analytic_on_room f ok _ (segment x hx).1).differentiableAt.hasFDerivAt.comp_hasDerivAt
      x (hasDerivAt_update (t i) j x))
    (fun x hx => (segment x hx).2) contracted (by simp only [z, Function.update_eq_self]; exact eq)

#print axioms StageHistory.transverse_tracking

end Hilbert16.CleanRoom
