import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CollarTopology
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CoupledPacket
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GlueRegularity
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.GluedPieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InterpolationDefect
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.JoinSourceSupport
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamGlue
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightPins
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.WeightedBandSources
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.WeightedSources
import Hilbert16.PackageProofs.FiniteChildIsolation.PieceSmooth
/-!
# Finite sources of the literal seam gluing

Weighted band sources and the original join sources give the exact
anti-Cauchy–Riemann defect, with uniform finite count, support and precision.
Source: 03-separation.tex:174–205,270–294,379–411.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic (pathDefect pathDefect_congr pathDefect_add pathDefect_mul)
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Assemble the finite supported sources with their original costs and
common constants on the original coupled domain in the forward window. Each
piece lives where the evaluation represents its raw label, which contains the
admitted band below the next collar.
Source: 03-separation.tex:174–205,270–294,379–411. -/
theorem exists_glued_source_data {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H : RateThreshold m} (sign : Bool) {p : Fin m} {ell : Space m}
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1)
    (piece : ∀ j : Fin m, j ≤ p →
      FormulaEvaluation E (coupledFormula sign j p ell)
        ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      (j < p → signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re) →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (count : ∀ j : Fin m, j ≤ p → ℕ)
    (source : ∀ j hj, Fin (count j hj) → PacketSource E sign j H)
    (hsupp : ∀ j hj q, Function.support (source j hj q).value ⊆ (T.geometry.room sign j).domain)
    (hpiece_exact : ∀ j hj z, z ∈ T.admittedRegion H sign j .band →
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ →
      pathDefect ((piece j hj).jet []) z = ∑ q, (source j hj q).value z)
    (join : ∀ j (hj : j < p), PacketSource E sign
      ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩ H)
    (hjoin_mechanism : ∀ j hj, (join j hj).mechanism = .join j (Nat.lt_succ_self _))
    (hjoin_value : ∀ j hj z, z ∈ (T.geometry.room sign j).collar →
      (join j hj).value z =
        ((piece ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) p.isLt⟩
          (by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hj)).jet [] z -
          (piece j hj.le).jet [] z) * pathDefect (rule sign j hj).value z)
    {N : ℕ} {c K : ℝ} (hcount : ∀ j hj, count j hj ≤ N)
    (hP : ∀ j hj q, c ≤ (source j hj q).precision ∧ (source j hj q).prefactor ≤ K ∧
      c ≤ (source j hj q).costLower)
    (hQ : ∀ j hj, c ≤ (join j hj).precision ∧ (join j hj).prefactor ≤ K ∧ c ≤ (join j hj).costLower) :
    ∃ (total : ℕ) (band : Fin total → Fin m) (source : ∀ q, PacketSource E sign (band q) H),
      total ≤ m * N + m ∧
      (∀ q, band q ≤ p) ∧
      (∀ q, Function.support (source q).value ⊆ (T.geometry.room sign (band q)).domain) ∧
      (∀ q z, (source q).value z ≠ 0 → band q < p →
        signedHeight sign z < (T.geometry.room sign (band q)).good z.re +
          (T.geometry.room sign (band q)).collarWidth z.re) ∧
      (∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
        pathDefect (seamGlue rule sign (bandPieceJets piece)) z = ∑ q, (source q).value z) ∧
      ∀ q, c ≤ (source q).precision ∧ (source q).prefactor ≤ K ∧ c ≤ (source q).costLower := by
  classical
  let j_fin : Fin (p.val + 1) → Fin m := fun j => ⟨j.val, lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) p.isLt⟩
  have hj_fin : ∀ j : Fin (p.val + 1), j_fin j ≤ p := fun j => by change j.val ≤ p.val; omega
  let j_join_fin : Fin p.val → Fin m := fun j => ⟨j.val, lt_trans j.isLt p.isLt⟩
  have hj_join : ∀ j : Fin p.val, j_join_fin j < p := fun j => by change j.val < p.val; exact j.isLt
  let next_fin : Fin p.val → Fin m := fun j => ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt (hj_join j)) p.isLt⟩
  have hnext_le : ∀ j : Fin p.val, next_fin j ≤ p := fun j => by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt (hj_join j)

  let Idx := (Σ j : Fin (p.val + 1), Fin (count (j_fin j) (hj_fin j))) ⊕ Fin p.val
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let srcBand : Idx → Fin m := fun x =>
    match x with
    | Sum.inl ⟨j, _⟩ => j_fin j
    | Sum.inr j => next_fin j
  have srcBand_le : ∀ x : Idx, srcBand x ≤ p := by
    intro x
    cases x with
    | inl j => exact hj_fin j.1
    | inr j => exact hnext_le j
  let srcOfIdx : ∀ x : Idx, PacketSource E sign (srcBand x) H := fun x =>
    match x with
    | Sum.inl ⟨j, q⟩ => weightedSource (source (j_fin j) (hj_fin j) q)
        (bandWeight rule sign (j_fin j) (hj_fin j))
        (fun z hz => norm_bandWeight_le_one rule sign (j_fin j) (hj_fin j) hz)
    | Sum.inr j => (join (j_join_fin j) (hj_join j))

  have h_in_band : ∀ q, Function.support (srcOfIdx (e q)).value ⊆
      (T.geometry.room sign (srcBand (e q))).domain := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro z hz
      have hnz : (srcOfIdx (Sum.inl ⟨j, q_piece⟩)).value z ≠ 0 := Function.mem_support.mp hz
      dsimp [srcOfIdx] at hnz
      have h_piece_nz : (source (j_fin j) (hj_fin j) q_piece).value z ≠ 0 := by
        intro h0
        apply hnz
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hsupp := hsupp (j_fin j) (hj_fin j) q_piece (Function.mem_support.mpr h_piece_nz)
      dsimp [srcBand]
      exact hsupp
    · dsimp [srcOfIdx, srcBand]
      exact joinSource_in_next_band (join (j_join_fin j_join) (hj_join j_join)) (hjoin_mechanism (j_join_fin j_join) (hj_join j_join))

  have h_stops : ∀ q z, (srcOfIdx (e q)).value z ≠ 0 → srcBand (e q) < p →
      signedHeight sign z < (T.geometry.room sign (srcBand (e q))).good z.re +
        (T.geometry.room sign (srcBand (e q))).collarWidth z.re := by
    intro q z
    rcases e q with ⟨j, q_piece⟩ | j_join
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      have hnz_s : (source (j_fin j) (hj_fin j) q_piece).value z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, mul_zero]
      have hz_dom := hsupp (j_fin j) (hj_fin j) q_piece (Function.mem_support.mpr hnz_s)
      have hs : (T.geometry.room sign (j_fin j)).start < z.re := by
        simpa only [T.geometry.common_start] using hz_dom.1
      have hnz_w : bandWeight rule sign (j_fin j) (hj_fin j) z ≠ 0 := by
        intro h0
        apply hval
        dsimp [weightedSource]
        rw [h0, zero_mul]
      exact bandWeight_stops_at_join rule sign (hj_fin j) hlt hs hnz_w
    · intro hval hlt
      dsimp [srcOfIdx, srcBand] at hval hlt ⊢
      exact joinSource_stops_at_next_join (join (j_join_fin j_join) (hj_join j_join)) (hjoin_mechanism (j_join_fin j_join) (hj_join j_join)) hval

  have hcount_bound : Fintype.card Idx ≤ m * N + m := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsum_le : (∑ j : Fin (p.val + 1), count (j_fin j) (hj_fin j)) ≤ (p.val + 1) * N := by
      have h1 : (∑ j : Fin (p.val + 1), count (j_fin j) (hj_fin j)) ≤ ∑ j : Fin (p.val + 1), N :=
        Finset.sum_le_sum (fun j _ => hcount (j_fin j) (hj_fin j))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hp_le : (p.val + 1) * N ≤ m * N := by
      have : p.val + 1 ≤ m := p.isLt
      nlinarith
    have hp_m : p.val ≤ m := le_of_lt p.isLt
    omega

  have h_within : ∀ q, (c ≤ (srcOfIdx (e q)).precision ∧ (srcOfIdx (e q)).prefactor ≤ K ∧ c ≤ (srcOfIdx (e q)).costLower) := by
    intro q
    rcases e q with ⟨j, q_piece⟩ | j_join
    · dsimp [srcOfIdx]
      exact hP (j_fin j) (hj_fin j) q_piece
    · dsimp [srcOfIdx]
      exact hQ (j_join_fin j_join) (hj_join j_join)

  have h_exact : ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ (seamGlue rule sign (bandPieceJets piece)) z Complex.I -
        Complex.I * fderiv ℝ (seamGlue rule sign (bandPieceJets piece)) z 1 =
      ∑ q, (srcOfIdx (e q)).value z := by
    intro z hz hwin
    change pathDefect (seamGlue rule sign (bandPieceJets piece)) z = ∑ q, (srcOfIdx (e q)).value z
    have h_sum_reindex : (∑ q, (srcOfIdx (e q)).value z) =
        (∑ j : Fin (p.val + 1), ∑ q : Fin (count (j_fin j) (hj_fin j)),
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) +
        ∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z := by
      have hsum1 : (∑ q, (srcOfIdx (e q)).value z) = ∑ x : Idx, (srcOfIdx x).value z :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum1, Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [h_sum_reindex]
    rcases coupled_domain_closed_cover T.geometry sign p z hz with ⟨j₀, hj₀, hclosed⟩ | ⟨j₀, hj₀, hcollar⟩
    · have hjoin_zero : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        dsimp [srcOfIdx]
        exact joinSource_zero_on_closed_piece (join (j_join_fin j) (hj_join j)) (hjoin_mechanism (j_join_fin j) (hj_join j)) (hj_join j) hclosed
      rw [hjoin_zero, add_zero]
      let j₀_idx : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀⟩
      have hpiece_sum : (∑ j : Fin (p.val + 1), ∑ q : Fin (count (j_fin j) (hj_fin j)),
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ q : Fin (count (j_fin j₀_idx) (hj_fin j₀_idx)),
            (source (j_fin j₀_idx) (hj_fin j₀_idx) q).value z := by
        have hsingle : (∑ j : Fin (p.val + 1), ∑ q : Fin (count (j_fin j) (hj_fin j)),
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
            ∑ q : Fin (count (j_fin j₀_idx) (hj_fin j₀_idx)),
              (srcOfIdx (Sum.inl ⟨j₀_idx, q⟩)).value z := by
          refine Finset.sum_eq_single j₀_idx (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
          dsimp [srcOfIdx, weightedSource]
          have hjne : j_fin j ≠ j₀ := by intro h; apply hne; ext; exact congr_arg (fun (x : Fin m) => x.val) h
          have hw0 := bandWeight_on_closed_piece rule sign hj₀ hclosed (j_fin j) (hj_fin j)
          rw [if_neg hjne] at hw0
          simp only [hw0, zero_mul, Finset.sum_const_zero]
        rw [hsingle]
        dsimp [srcOfIdx, weightedSource]
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        have hw1 := bandWeight_on_closed_piece rule sign hj₀ hclosed (j_fin j₀_idx) (hj_fin j₀_idx)
        rw [if_pos heq] at hw1
        simp only [hw1, one_mul]
      rw [hpiece_sum]
      have hz_adm : z ∈ T.admittedRegion H sign (j_fin j₀_idx) .band := by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact ⟨coupledClosedInterior_belowSide T.geometry hj₀ hclosed hz, hwin⟩
      have hz_dom : z ∈ E.domain sign
          ⟨(j_fin j₀_idx).castSucc, prefixCoefficients ell (j_fin j₀_idx)⟩ := by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact (coupledPiece_mem_closed hdomain hj₀ hclosed hz hwin).2
      have hexact := hpiece_exact (j_fin j₀_idx) (hj_fin j₀_idx) z hz_adm hz_dom
      rw [← hexact]
      have hloc := (seamGlue_local rule left right sign (bandPieceJets piece)).1 (j_fin j₀_idx) (hj_fin j₀_idx) z (by
        have heq : j_fin j₀_idx = j₀ := by ext; rfl
        rw [heq]
        exact hclosed)
      rw [pathDefect_congr hloc]
      have hjet : bandPieceJets piece (j_fin j₀_idx) = (piece (j_fin j₀_idx) (hj_fin j₀_idx)).jet [] := by
        unfold bandPieceJets
        rw [dif_pos (hj_fin j₀_idx)]
      rw [hjet]
    · let j₀_join : Fin p.val := ⟨j₀.val, hj₀⟩
      let j₀_piece : Fin (p.val + 1) := ⟨j₀.val, Nat.lt_succ_of_le hj₀.le⟩
      let next_piece : Fin (p.val + 1) := ⟨j₀.val + 1, Nat.succ_lt_succ hj₀⟩
      let jA := j_fin j₀_piece
      let hjA := hj_fin j₀_piece
      let jB := j_fin next_piece
      let hjB := hj_fin next_piece
      let jJ := j_join_fin j₀_join
      let hjJ := hj_join j₀_join
      have heqA : jA = j₀ := by ext; rfl
      have heqB_val : jB.val = j₀.val + 1 := rfl
      have hjnext : j₀.val + 1 < m := by have := p.isLt; change j₀.val < p.val at hj₀; omega
      let next : Fin m := ⟨j₀.val + 1, hjnext⟩
      have heqB : jB = next := by ext; rfl
      obtain ⟨hzA', hzB'⟩ := coupledPiece_mem_collar hdomain hj₀ hjnext hcollar hwin
      obtain ⟨hbA', hbB', _⟩ := coupledCollar_belowSide_next T.geometry hjnext hcollar
      have haA : z ∈ T.admittedRegion H sign jA .band := by rw [heqA]; exact ⟨hbA', hwin⟩
      have haB : z ∈ T.admittedRegion H sign jB .band := by rw [heqB]; exact ⟨hbB', hwin⟩
      have hzA : z ∈ (T.geometry.room sign jA).domain ∩
          E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩ := by rw [heqA]; exact hzA'
      have hzB : z ∈ (T.geometry.room sign jB).domain ∩
          E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩ := by rw [heqB]; exact hzB'
      let χ := (rule sign j₀ hj₀).value
      let a := (piece jA hjA).jet []
      let b := (piece jB hjB).jet []

      have hjoin_sum : (∑ j : Fin p.val, (srcOfIdx (Sum.inr j)).value z) =
          (join jJ hjJ).value z := by
        refine Finset.sum_eq_single j₀_join (fun j _ hne => ?_) (fun h => (h (Finset.mem_univ _)).elim)
        dsimp [srcOfIdx]
        have hjne : j_join_fin j ≠ j₀ := by
          intro h
          apply hne
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        exact joinSource_zero_on_other_collar (join (j_join_fin j) (hj_join j)) (hjoin_mechanism (j_join_fin j) (hj_join j)) hjne hcollar
      rw [hjoin_sum]
      have hcollar' : z ∈ (T.geometry.room sign jJ).collar := by
        have : jJ = j₀ := by ext; rfl
        rwa [this]
      have hQ_val := hjoin_value jJ hjJ z hcollar'
      have ha_val : ((piece jJ hjJ.le).jet []) z = a z := by
        have hj_eq : jJ = jA := by ext; rfl
        cases hj_eq
        rfl
      have hb_val : ((piece ⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩
          (by change jJ.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjJ)).jet []) z = b z := by
        have hj_eq : (⟨jJ.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjJ) p.isLt⟩ : Fin m) = jB := by ext; rfl
        cases hj_eq
        rfl
      have hrule_eq : (rule sign jJ hjJ).value = χ := by
        have : jJ = j₀ := by ext; rfl
        cases this
        rfl
      rw [ha_val, hb_val, hrule_eq] at hQ_val
      change (join jJ hjJ).value z = (b z - a z) * pathDefect χ z at hQ_val
      rw [hQ_val]

      let S : Finset (Fin (p.val + 1)) := {j₀_piece, next_piece}
      have hne_pieces : j₀_piece ≠ next_piece := by
        intro h
        have := congr_arg Fin.val h
        dsimp [j₀_piece, next_piece] at this
        omega
      have hsum_S : (∑ j : Fin (p.val + 1), ∑ q : Fin (count (j_fin j) (hj_fin j)),
          (srcOfIdx (Sum.inl ⟨j, q⟩)).value z) =
          ∑ j ∈ S, ∑ q : Fin (count (j_fin j) (hj_fin j)),
            (srcOfIdx (Sum.inl ⟨j, q⟩)).value z := by
        have hS_sub : S ⊆ Finset.univ := Finset.subset_univ _
        refine (Finset.sum_subset hS_sub (fun j _ hj_not_in_S => ?_)).symm
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not_in_S
        dsimp [srcOfIdx, weightedSource]
        have hne1 : j_fin j ≠ j₀ := by
          intro h
          apply hj_not_in_S.1
          ext
          exact congr_arg (fun (x : Fin m) => x.val) h
        have hne2 : (j_fin j).val ≠ j₀.val + 1 := by
          intro h
          apply hj_not_in_S.2
          ext
          exact h
        have hw := bandWeight_on_collar rule sign hj₀ hcollar (j_fin j) (hj_fin j)
        rw [if_neg hne1, if_neg hne2] at hw
        simp only [hw, zero_mul, Finset.sum_const_zero]
      rw [hsum_S]
      have hnot_mem : j₀_piece ∉ ({next_piece} : Finset (Fin (p.val + 1))) := by
        simp only [Finset.mem_singleton]
        exact hne_pieces
      rw [Finset.sum_insert hnot_mem, Finset.sum_singleton]
      dsimp [srcOfIdx, weightedSource]
      have hwA := bandWeight_on_collar rule sign hj₀ hcollar jA hjA
      rw [if_pos heqA] at hwA
      have hwB := bandWeight_on_collar rule sign hj₀ hcollar jB hjB
      have hB_ne : jB ≠ j₀ := by intro h; have := congr_arg Fin.val h; omega
      rw [if_neg hB_ne, if_pos heqB_val] at hwB
      rw [hwA, hwB]
      have hP_A : (∑ q : Fin (count jA hjA), (1 - χ z) * (source jA hjA q).value z) =
          (1 - χ z) * pathDefect a z := by
        rw [← Finset.mul_sum]
        rw [← hpiece_exact jA hjA z haA hzA.2]
      have hP_B : (∑ q : Fin (count jB hjB), χ z * (source jB hjB q).value z) =
          χ z * pathDefect b z := by
        rw [← Finset.mul_sum]
        rw [← hpiece_exact jB hjB z haB hzB.2]
      rw [hP_A, hP_B]

      have ha_diff : DifferentiableAt ℝ a z := by
        have hopen : IsOpen ((T.geometry.room sign jA).domain ∩
            E.domain sign ⟨jA.castSucc, prefixCoefficients ell jA⟩) :=
          (Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := coupledPiece_jet_contDiffOn E sign jA p ell (piece jA hjA)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzA)).differentiableAt (by simp)
      have hb_diff : DifferentiableAt ℝ b z := by
        have hopen : IsOpen ((T.geometry.room sign jB).domain ∩
            E.domain sign ⟨jB.castSucc, prefixCoefficients ell jB⟩) :=
          (Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen _).inter (E.domain_open sign _)
        have hjet_smooth := coupledPiece_jet_contDiffOn E sign jB p ell (piece jB hjB)
        exact (hjet_smooth.contDiffAt (hopen.mem_nhds hzB)).differentiableAt (by simp)
      have hχ_diff : DifferentiableAt ℝ χ z := by
        have hopen := inner_collar_isOpen T.geometry sign j₀ hjnext
        exact ((rule sign j₀ hj₀).smooth.contDiffAt (hopen.mem_nhds hcollar)).differentiableAt (by simp)

      have hloc := (seamGlue_local rule left right sign (bandPieceJets piece)).2.1 j₀ hj₀ z hcollar
      have hjetA : bandPieceJets piece j₀ = a := by
        have : j₀ = jA := by ext; rfl
        rw [this]
        unfold bandPieceJets
        rw [dif_pos hjA]
      have hjetB : bandPieceJets piece ⟨j₀.val + 1, by omega⟩ = b := by
        have : (⟨j₀.val + 1, by omega⟩ : Fin m) = jB := by ext; rfl
        rw [this]
        unfold bandPieceJets
        rw [dif_pos hjB]
      simp only [hjetA, hjetB] at hloc
      rw [pathDefect_congr hloc]
      rw [pathDefect_interpolation hχ_diff ha_diff hb_diff]

  exact ⟨Fintype.card Idx, fun q => srcBand (e q), fun q => srcOfIdx (e q),
    hcount_bound, fun q => srcBand_le (e q), h_in_band, h_stops, h_exact, h_within⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
