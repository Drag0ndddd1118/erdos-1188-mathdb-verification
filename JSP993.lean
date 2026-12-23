import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# JSP-000993 / Erdős Problem #1188 — Lean 4 Formalization

Counting minimal (irredundant) distinct covering systems with bounded moduli:
let `F(x)` denote the number of minimal distinct covering systems of `ℤ` whose moduli all lie in
`[2, x]` (with systems sharing the same moduli but differing in residues counted separately).

This file formalizes:
1. Canonical definitions of minimal distinct covering systems and `F(x)` matching
   [erdosproblems.com/1188](https://www.erdosproblems.com/1188) and JSP-000993.
2. **Local Lemma** (`local_lemma`): in every minimal covering system, any prime `p` dividing some
   modulus divides at least `p` moduli in the system (Martins 2026, Thm 1.3; Jenkin–Simpson 2003).
3. **`√x`-Smoothness** (`moduli_sqrt_smooth`): every modulus in a minimal distinct covering system
   with moduli `≤ x` has all prime factors `≤ √x` (Martins 2026, Cor 1.4).
4. **Upper Bounds** (`F_le_prod_smooth`, `F_le_pow`, `log_F_le`):
   `F(x) ≤ ∏_{2 ≤ n ≤ x, P⁺(n) ≤ √x} (n + 1) ≤ (x + 1)^x` and `log F(x) ≤ x log(x + 1)`.
5. **Explicit Lower Bound** (`F_ge_prod_prime_fact`): via the prime-power sorting construction
   (Martins 2026, Construction 3.1 / Thm 1.2), for every prime `P ≥ 5` with `P(P + 3) ≤ x`,
   `F(x) ≥ ∏_{p < P, p prime} (p - 1)!`.
6. **Asymptotic Resolution** (`erdos_1188_tendsto_one`): combining the explicit lower bound with
   Bertrand's postulate and Chebyshev's elementary lower bound on `π(P - 1)`,
   `lim_{x → ∞} log(log(F(x))) / log(x) = 1`, i.e., `F(x) = exp(x^(1 + o(1)))`.
-/

open Filter Topology
open scoped BigOperators

namespace JSP993

/-! ## Section 1: Core Definitions -/

/-- A congruence class `(n, a)` represents `a (mod n)` with modulus `n > 1` and reduced residue
`0 ≤ a < n`. -/
def IsValidClass (c : ℕ × ℕ) : Prop :=
  1 < c.1 ∧ c.2 < c.1

/-- An integer `z` belongs to the congruence class `(n, a)` when `z % n = a`. -/
def InClass (c : ℕ × ℕ) (z : ℤ) : Prop :=
  z % (c.1 : ℤ) = (c.2 : ℤ)

/-- All classes in `S` have pairwise distinct moduli. -/
def IsDistinctModuli (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 = c₂.1 → c₁ = c₂

/-- `S` covers every integer. -/
def IsCovering (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ z : ℤ, ∃ c ∈ S, InClass c z

/-- `S` is a minimal (irredundant) covering system: it covers `ℤ` and no proper subset covers `ℤ`. -/
def IsMinimalCovering (S : Finset (ℕ × ℕ)) : Prop :=
  IsCovering S ∧ ∀ T ⊂ S, ¬ IsCovering T

/-- `S` is a minimal distinct covering system with all moduli in `[2, x]`. -/
def IsMinimalDistinctCoveringUpTo (x : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ c ∈ S, IsValidClass c ∧ c.1 ≤ x) ∧ IsDistinctModuli S ∧ IsMinimalCovering S

/-- All valid congruence classes with modulus in `[2, x]`. -/
def allClassesUpTo (x : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 x).biUnion fun n =>
    (Finset.range n).image (fun a => (n, a))

lemma mem_allClassesUpTo {x : ℕ} {c : ℕ × ℕ} :
    c ∈ allClassesUpTo x ↔ IsValidClass c ∧ c.1 ≤ x := by
  simp only [allClassesUpTo, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range, IsValidClass]
  constructor
  · rintro ⟨n, ⟨h2, hnx⟩, a, han, rfl⟩
    exact ⟨⟨by omega, han⟩, hnx⟩
  · rintro ⟨⟨h1, h2⟩, hnx⟩
    exact ⟨c.1, ⟨by omega, hnx⟩, c.2, h2, rfl⟩

/-- The finite set of all minimal distinct covering systems with moduli in `[2, x]`. -/
noncomputable def coveringSystemsUpTo (x : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (allClassesUpTo x).powerset.filter (IsMinimalDistinctCoveringUpTo x)

lemma mem_coveringSystemsUpTo {x : ℕ} {S : Finset (ℕ × ℕ)} :
    S ∈ coveringSystemsUpTo x ↔ IsMinimalDistinctCoveringUpTo x S := by
  classical
  simp only [coveringSystemsUpTo, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun c hc => mem_allClassesUpTo.mpr (h.1 c hc), h⟩

/-- `F(x)` counts the minimal distinct covering systems of `ℤ` with all moduli in `[2, x]`. -/
noncomputable def F (x : ℕ) : ℕ :=
  (coveringSystemsUpTo x).card

/-- Minimality is equivalent to every class possessing a private integer covered by no other class. -/
lemma isMinimalCovering_iff_private (S : Finset (ℕ × ℕ)) :
    IsMinimalCovering S ↔
      IsCovering S ∧ ∀ c ∈ S, ∃ z : ℤ, InClass c z ∧ ∀ c' ∈ S, c' ≠ c → ¬ InClass c' z := by
  classical
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun c hc => ?_⟩
    have hss : S.erase c ⊂ S := Finset.erase_ssubset hc
    have hnc : ¬ IsCovering (S.erase c) := hmin (S.erase c) hss
    simp only [IsCovering, not_forall, not_exists, not_and] at hnc
    obtain ⟨z, hz⟩ := hnc
    obtain ⟨c₀, hc₀S, hcz⟩ := hcov z
    have heq : c₀ = c := by
      by_contra hne
      exact hz c₀ (Finset.mem_erase.mpr ⟨hne, hc₀S⟩) hcz
    subst heq
    exact ⟨z, hcz, fun c' hc' hne => hz c' (Finset.mem_erase.mpr ⟨hne, hc'⟩)⟩
  · rintro ⟨hcov, hpriv⟩
    refine ⟨hcov, fun T hTS hTcov => ?_⟩
    obtain ⟨c, hcS, hcT⟩ := Finset.exists_of_ssubset hTS
    obtain ⟨z, _, hother⟩ := hpriv c hcS
    obtain ⟨c', hc'T, hc'z⟩ := hTcov z
    have hne : c' ≠ c := fun h => hcT (h ▸ hc'T)
    exact hother c' (hTS.1 hc'T) hne hc'z

lemma inClass_iff_modEq {c : ℕ × ℕ} (hc : IsValidClass c) (z : ℤ) :
    InClass c z ↔ z ≡ (c.2 : ℤ) [ZMOD (c.1 : ℤ)] := by
  simp only [InClass, Int.ModEq]
  have hmod : (c.2 : ℤ) % (c.1 : ℤ) = (c.2 : ℤ) := by
    exact_mod_cast Nat.mod_eq_of_lt hc.2
  rw [hmod]

lemma inClass_of_nat_modEq {c : ℕ × ℕ} (hc : IsValidClass c) {n : ℕ}
    (h : n ≡ c.2 [MOD c.1]) : InClass c (n : ℤ) := by
  rw [inClass_iff_modEq hc]
  exact Int.natCast_modEq_iff.mpr h

lemma nat_modEq_of_inClass {c : ℕ × ℕ} (hc : IsValidClass c) {n : ℕ}
    (h : InClass c (n : ℤ)) : n ≡ c.2 [MOD c.1] := by
  rw [inClass_iff_modEq hc] at h
  exact Int.natCast_modEq_iff.mp h

/-! ## Section 2: Local Lemma, `√x`-Smoothness, and Upper Bounds -/

private lemma coprime_finset_lcm {p : ℕ} {α : Type*} (S : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ S, p.Coprime (f x)) : p.Coprime (S.lcm f) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    have h1 : p.Coprime (f a) := h a (Finset.mem_insert_self a s)
    have h2 : p.Coprime (s.lcm f) := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact (h1.mul_right h2).coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

/-- **Local Lemma** (Martins 2026, Theorem 1.3; Jenkin–Simpson 2003):
In any minimal covering system with all moduli `> 1`, if a prime `p` divides some modulus,
then at least `p` classes in the system have moduli divisible by `p`. -/
theorem local_lemma {S : Finset (ℕ × ℕ)} (hval : ∀ c ∈ S, IsValidClass c)
    (hmin : IsMinimalCovering S) {p : ℕ} (hp : p.Prime)
    {c₀ : ℕ × ℕ} (hc₀ : c₀ ∈ S) (hdvd : p ∣ c₀.1) :
    p ≤ (S.filter (fun c => p ∣ c.1)).card := by
  classical
  have hS_ne : S.Nonempty := ⟨c₀, hc₀⟩
  obtain ⟨cStar, hcStar_mem, hcStar_max⟩ :=
    Finset.exists_max_image S (fun c => c.1.factorization p) hS_ne
  set e : ℕ := cStar.1.factorization p
  have hc₀_pos : 0 < c₀.1 := by have := (hval c₀ hc₀).1; omega
  have he_pos : 1 ≤ e := by
    have h1 : 1 ≤ c₀.1.factorization p :=
      (hp.dvd_iff_one_le_factorization hc₀_pos.ne').mp hdvd
    exact le_trans h1 (hcStar_max c₀ hc₀)
  set M : ℕ := S.lcm (fun c => c.1 / p ^ (c.1.factorization p))
  have hp_cop_M : p.Coprime M := by
    apply coprime_finset_lcm
    intro c hc
    have hc_pos : 0 < c.1 := by have := (hval c hc).1; omega
    have hndvd : ¬ p ∣ c.1 / p ^ (c.1.factorization p) :=
      Nat.not_dvd_ordCompl hp hc_pos.ne'
    exact hp.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨hcov, hpriv⟩ := (isMinimalCovering_iff_private S).mp hmin
  obtain ⟨z₀, hz₀_in, hz₀_priv⟩ := hpriv cStar hcStar_mem
  let zOf : Fin p → ℤ := fun r => z₀ + (r.1 : ℤ) * ((p ^ (e - 1) * M : ℕ) : ℤ)
  have hcover_r : ∀ r : Fin p, ∃ c ∈ S.filter (fun c => p ∣ c.1),
      InClass c (zOf r) ∧ c.1.factorization p = e := by
    intro r
    obtain ⟨c, hcS, hcin⟩ := hcov (zOf r)
    have hc_le : c.1.factorization p ≤ e := hcStar_max c hcS
    have hc_eq : c.1.factorization p = e := by
      by_contra hne
      have hlt : c.1.factorization p < e := lt_of_le_of_ne hc_le hne
      have hc_ne_star : c ≠ cStar := fun h => by subst h; exact hne rfl
      have hpow_dvd : p ^ (c.1.factorization p) ∣ p ^ (e - 1) :=
        Nat.pow_dvd_pow p (by omega)
      have hrem_dvd : c.1 / p ^ (c.1.factorization p) ∣ M :=
        Finset.dvd_lcm hcS
      have hc_dvd : c.1 ∣ p ^ (e - 1) * M := by
        have hmul := Nat.mul_dvd_mul hpow_dvd hrem_dvd
        rwa [Nat.ordProj_mul_ordCompl_eq_self] at hmul
      have hmod : zOf r ≡ z₀ [ZMOD (c.1 : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have : z₀ - zOf r = -((r.1 : ℤ) * ((p ^ (e - 1) * M : ℕ) : ℤ)) := by
          dsimp [zOf]; ring
        rw [this]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hc_dvd) _)
      have hz₀_c : InClass c z₀ := by
        rw [inClass_iff_modEq (hval c hcS)] at hcin ⊢
        exact hmod.symm.trans hcin
      exact hz₀_priv c hcS hc_ne_star hz₀_c
    have hp_dvd_c : p ∣ c.1 := by
      have hc_pos : 0 < c.1 := by have := (hval c hcS).1; omega
      exact (hp.dvd_iff_one_le_factorization hc_pos.ne').mpr (by omega)
    exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hp_dvd_c⟩, hcin, hc_eq⟩
  choose f hf_mem hf_in hf_val using hcover_r
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ heq
    set c := f r₁
    have hcS : c ∈ S := (Finset.mem_filter.mp (hf_mem r₁)).1
    have h1 : InClass c (zOf r₁) := hf_in r₁
    have h2 : InClass c (zOf r₂) := heq ▸ hf_in r₂
    rw [inClass_iff_modEq (hval c hcS)] at h1 h2
    have h12 : zOf r₁ ≡ zOf r₂ [ZMOD (c.1 : ℤ)] := h1.trans h2.symm
    have hpe_dvd_c : p ^ e ∣ c.1 := by
      rw [← hf_val r₁]
      exact Nat.ordProj_dvd c.1 p
    have hpe_dvd_diff : ((p ^ e : ℕ) : ℤ) ∣ zOf r₂ - zOf r₁ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpe_dvd_c) (Int.modEq_iff_dvd.mp h12)
    have hdiff : zOf r₂ - zOf r₁ =
        ((r₂.1 : ℤ) - (r₁.1 : ℤ)) * ((p ^ (e - 1) : ℕ) : ℤ) * (M : ℤ) := by
      dsimp [zOf]; ring
    rw [hdiff] at hpe_dvd_diff
    have hpe_eq : ((p ^ e : ℕ) : ℤ) = (p : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) := by
      have : p ^ e = p * p ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [hpe_eq] at hpe_dvd_diff
    have hpos : ((p ^ (e - 1) : ℕ) : ℤ) ≠ 0 := by
      exact_mod_cast (pow_pos hp.pos (e - 1)).ne'
    have hp_dvd_mul : (p : ℤ) ∣ ((r₂.1 : ℤ) - (r₁.1 : ℤ)) * (M : ℤ) := by
      obtain ⟨k, hk⟩ := hpe_dvd_diff
      refine ⟨k, ?_⟩
      have : ((r₂.1 : ℤ) - (r₁.1 : ℤ)) * (M : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) =
          (p : ℤ) * k * ((p ^ (e - 1) : ℕ) : ℤ) := by linarith
      exact mul_right_cancel₀ hpos this
    have hp_cop_int : IsCoprime (p : ℤ) (M : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr hp_cop_M
    have hp_dvd_sub : (p : ℤ) ∣ (r₂.1 : ℤ) - (r₁.1 : ℤ) :=
      hp_cop_int.dvd_of_dvd_mul_right hp_dvd_mul
    have hlt1 : r₁.1 < p := r₁.2
    have hlt2 : r₂.1 < p := r₂.2
    have hmod_eq : r₁.1 % p = r₂.1 % p := by
      have hme : (r₁.1 : ℤ) ≡ (r₂.1 : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr hp_dvd_sub
      exact_mod_cast Int.natCast_modEq_iff.mp hme
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq
    exact Fin.ext hmod_eq
  have hcard : (Finset.univ.image f).card ≤ (S.filter (fun c => p ∣ c.1)).card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr fun r _ => hf_mem r)
  rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard

/-- **`√x`-Smoothness** (Martins 2026, Corollary 1.4):
Every modulus in a minimal distinct covering system with moduli `≤ x` has all prime factors `≤ √x`. -/
theorem moduli_sqrt_smooth {x : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : IsMinimalDistinctCoveringUpTo x S) {c : ℕ × ℕ} (hc : c ∈ S)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ c.1) : p * p ≤ x := by
  classical
  have hloc := local_lemma (fun c' hc' => (hS.1 c' hc').1) hS.2.2 hp hc hdvd
  set T := S.filter (fun c' => p ∣ c'.1)
  have hT_le : T.card ≤ x / p := by
    have hinj : Set.InjOn (fun c' : ℕ × ℕ => c'.1 / p) (T : Set (ℕ × ℕ)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      have heq' : c₁.1 / p = c₂.1 / p := heq
      have hm : c₁.1 = c₂.1 := by
        calc c₁.1 = p * (c₁.1 / p) := (Nat.mul_div_cancel' h1.2).symm
          _ = p * (c₂.1 / p) := by rw [heq']
          _ = c₂.1 := Nat.mul_div_cancel' h2.2
      exact hS.2.1 c₁ h1.1 c₂ h2.1 hm
    have hsub : T.image (fun c' => c'.1 / p) ⊆ Finset.Icc 1 (x / p) := by
      intro k hk
      obtain ⟨c', hc'T, rfl⟩ := Finset.mem_image.mp hk
      have hmem := Finset.mem_filter.mp hc'T
      have hpos : 0 < c'.1 := by have := (hS.1 c' hmem.1).1.1; omega
      have hle : c'.1 ≤ x := (hS.1 c' hmem.1).2
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hle⟩
      have : p ≤ c'.1 := Nat.le_of_dvd hpos hmem.2
      exact Nat.div_pos this hp.pos
    calc
      T.card = (T.image (fun c' => c'.1 / p)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (x / p)).card := Finset.card_le_card hsub
      _ = x / p := by simp
  have hp_le : p ≤ x / p := le_trans hloc hT_le
  exact (Nat.le_div_iff_mul_le hp.pos).mp hp_le

/-- The set of `√x`-smooth integers in `[2, x]`. -/
noncomputable def smoothModuliUpTo (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter (fun n => ∀ p, p.Prime → p ∣ n → p * p ≤ x)

/-- **Upper Bound via `√x`-Smooth Moduli** (Martins 2026, Theorem 1.5):
`F(x) ≤ ∏_{2 ≤ n ≤ x, P⁺(n) ≤ √x} (n + 1)`. -/
theorem F_le_prod_smooth (x : ℕ) :
    F x ≤ ∏ n ∈ smoothModuliUpTo x, (n + 1) := by
  classical
  let α := ∀ n : smoothModuliUpTo x, Fin (n.1 + 1)
  let encode : coveringSystemsUpTo x → α := fun S n =>
    if h : ∃ c ∈ S.1, c.1 = n.1 then
      let c := Classical.choose h
      have hc : c ∈ S.1 ∧ c.1 = n.1 := Classical.choose_spec h
      ⟨c.2, by
        have hS := mem_coveringSystemsUpTo.mp S.2
        have hv := (hS.1 c hc.1).1.2
        omega⟩
    else
      ⟨n.1, Nat.lt_succ_self n.1⟩
  have hinj : Function.Injective encode := by
    intro S₁ S₂ heq
    apply Subtype.ext
    ext c
    have hS₁ := mem_coveringSystemsUpTo.mp S₁.2
    have hS₂ := mem_coveringSystemsUpTo.mp S₂.2
    have hmem_iff : ∀ (S : coveringSystemsUpTo x) (n : smoothModuliUpTo x) (a : ℕ) (ha : a < n.1),
        (n.1, a) ∈ S.1 ↔ (encode S n).1 = a := by
      intro S n a ha
      have hS := mem_coveringSystemsUpTo.mp S.2
      dsimp only [encode]
      split_ifs with h
      · set c₀ := Classical.choose h
        have hc₀ : c₀ ∈ S.1 ∧ c₀.1 = n.1 := Classical.choose_spec h
        constructor
        · intro hna
          have heqc := hS.2.1 c₀ hc₀.1 (n.1, a) hna hc₀.2
          exact congrArg Prod.snd heqc
        · intro heqa
          have : c₀ = (n.1, a) := Prod.ext hc₀.2 heqa
          exact this ▸ hc₀.1
      · constructor
        · intro hna
          exact absurd ⟨(n.1, a), hna, rfl⟩ h
        · intro heqa
          dsimp at heqa
          omega
    constructor
    · intro hc₁
      have hvc := hS₁.1 c hc₁
      have hsm : c.1 ∈ smoothModuliUpTo x := by
        simp only [smoothModuliUpTo, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by have := hvc.1.1; omega, hvc.2⟩,
          fun p hp hdvd => moduli_sqrt_smooth hS₁ hc₁ hp hdvd⟩
      have h1 : (encode S₁ ⟨c.1, hsm⟩).1 = c.2 :=
        (hmem_iff S₁ ⟨c.1, hsm⟩ c.2 hvc.1.2).mp (by rwa [Prod.mk.eta])
      have h2 : (encode S₂ ⟨c.1, hsm⟩).1 = c.2 := by
        have := congrFun heq ⟨c.1, hsm⟩
        rw [← this]; exact h1
      have := (hmem_iff S₂ ⟨c.1, hsm⟩ c.2 hvc.1.2).mpr h2
      rwa [Prod.mk.eta] at this
    · intro hc₂
      have hvc := hS₂.1 c hc₂
      have hsm : c.1 ∈ smoothModuliUpTo x := by
        simp only [smoothModuliUpTo, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by have := hvc.1.1; omega, hvc.2⟩,
          fun p hp hdvd => moduli_sqrt_smooth hS₂ hc₂ hp hdvd⟩
      have h2 : (encode S₂ ⟨c.1, hsm⟩).1 = c.2 :=
        (hmem_iff S₂ ⟨c.1, hsm⟩ c.2 hvc.1.2).mp (by rwa [Prod.mk.eta])
      have h1 : (encode S₁ ⟨c.1, hsm⟩).1 = c.2 := by
        have := congrFun heq ⟨c.1, hsm⟩
        rw [this]; exact h2
      have := (hmem_iff S₁ ⟨c.1, hsm⟩ c.2 hvc.1.2).mpr h1
      rwa [Prod.mk.eta] at this
  calc
    F x = Fintype.card (coveringSystemsUpTo x) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card α := Fintype.card_le_of_injective encode hinj
    _ = ∏ n : smoothModuliUpTo x, (n.1 + 1) := by
      simp [α, Fintype.card_pi, Fintype.card_fin]
    _ = ∏ n ∈ smoothModuliUpTo x, (n + 1) := Finset.prod_coe_sort _ _

/-- Elementary power upper bound `F(x) ≤ (x + 1)^x`. -/
theorem F_le_pow (x : ℕ) : F x ≤ (x + 1) ^ x := by
  classical
  calc
    F x ≤ ∏ n ∈ smoothModuliUpTo x, (n + 1) := F_le_prod_smooth x
    _ ≤ ∏ _n ∈ smoothModuliUpTo x, (x + 1) := by
      refine Finset.prod_le_prod' fun n hn => ?_
      have hle : n ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      omega
    _ = (x + 1) ^ (smoothModuliUpTo x).card := Finset.prod_const (x + 1)
    _ ≤ (x + 1) ^ x := by
      apply Nat.pow_le_pow_right (by omega)
      have hsub : smoothModuliUpTo x ⊆ Finset.Icc 2 x := Finset.filter_subset _ _
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc] at hcard
      omega

/-- Logarithmic upper bound: for all `x : ℕ`, `log F(x) ≤ x * log (x + 1)`. -/
theorem log_F_le (x : ℕ) : Real.log (F x : ℝ) ≤ (x : ℝ) * Real.log ((x : ℝ) + 1) := by
  by_cases hF : F x = 0
  · rw [hF, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Nat.cast_nonneg x) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x]))
  · have hpos : (0 : ℝ) < (F x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF)
    have hle : (F x : ℝ) ≤ ((x : ℝ) + 1) ^ x := by exact_mod_cast F_le_pow x
    calc
      Real.log (F x : ℝ) ≤ Real.log (((x : ℝ) + 1) ^ x) := Real.log_le_log hpos hle
      _ = (x : ℝ) * Real.log ((x : ℝ) + 1) := by rw [Real.log_pow]

/-! ## Section 3: Explicit Lower Bound via Prime-Power Sorting (Martins 2026, Construction 3.1) -/

/-- All primes strictly less than `P`. -/
def primesLt (P : ℕ) : Finset ℕ :=
  (Finset.range P).filter Nat.Prime

/-- Maximum exponent `a ≥ 1` such that `p ^ a < P` (valid when `p.Prime` and `p < P`). -/
def maxExp (P p : ℕ) : ℕ :=
  Nat.log p (P - 1)

lemma one_le_maxExp {P p : ℕ} (hp : p.Prime) (hpP : p < P) : 1 ≤ maxExp P p := by
  dsimp [maxExp]
  exact Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)

lemma pow_maxExp_lt {P p : ℕ} (hp : p.Prime) (hpP : p < P) : p ^ maxExp P p < P := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : p ^ maxExp P p ≤ P - 1 := Nat.pow_log_le_self p (by omega)
  omega

/-- Reduced CRT residue in `[0, m₁ * m₂)`. -/
def crtResidue (m₁ m₂ a₁ a₂ : ℕ) (h : m₁.Coprime m₂) : ℕ :=
  (Nat.chineseRemainder h a₁ a₂).1 % (m₁ * m₂)

lemma crtResidue_lt {m₁ m₂ a₁ a₂ : ℕ} (h : m₁.Coprime m₂) (hm : 0 < m₁ * m₂) :
    crtResidue m₁ m₂ a₁ a₂ h < m₁ * m₂ :=
  Nat.mod_lt _ hm

lemma crtResidue_modEq_left {m₁ m₂ a₁ a₂ : ℕ} (h : m₁.Coprime m₂) :
    crtResidue m₁ m₂ a₁ a₂ h ≡ a₁ [MOD m₁] := by
  have h1 : (Nat.chineseRemainder h a₁ a₂).1 % (m₁ * m₂) ≡ (Nat.chineseRemainder h a₁ a₂).1 [MOD m₁] :=
    Nat.ModEq.of_dvd (dvd_mul_right m₁ m₂) (Nat.mod_modEq _ _)
  exact h1.trans (Nat.chineseRemainder h a₁ a₂).2.1

lemma crtResidue_modEq_right {m₁ m₂ a₁ a₂ : ℕ} (h : m₁.Coprime m₂) :
    crtResidue m₁ m₂ a₁ a₂ h ≡ a₂ [MOD m₂] := by
  have h1 : (Nat.chineseRemainder h a₁ a₂).1 % (m₁ * m₂) ≡ (Nat.chineseRemainder h a₁ a₂).1 [MOD m₂] :=
    Nat.ModEq.of_dvd (dvd_mul_left m₂ m₁) (Nat.mod_modEq _ _)
  exact h1.trans (Nat.chineseRemainder h a₁ a₂).2.2

/-- The auxiliary padding `d₀ ∈ {P + 1, P + 3}` for residue `0 mod P` in Construction 3.1. -/
def auxPad (P : ℕ) : ℕ :=
  if (P + 1) % 4 = 2 then P + 1 else P + 3

lemma auxPad_le (P : ℕ) : auxPad P ≤ P + 3 := by
  dsimp [auxPad]; split_ifs <;> omega

lemma auxPad_ge (P : ℕ) : P + 1 ≤ auxPad P := by
  dsimp [auxPad]; split_ifs <;> omega

lemma auxPad_mod_four {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) : auxPad P % 4 = 2 := by
  have hodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two (by omega))
  dsimp [auxPad]
  split_ifs with h
  · exact h
  · omega

lemma auxPad_coprime {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) : P.Coprime (auxPad P) := by
  rw [hP.coprime_iff_not_dvd]
  intro hdvd
  have h1 : P ∣ auxPad P - P := Nat.dvd_sub hdvd (dvd_refl P)
  have h2 : auxPad P - P ≤ 3 := by have := auxPad_le P; omega
  have h3 : 1 ≤ auxPad P - P := by have := auxPad_ge P; omega
  have h4 : P ≤ auxPad P - P := Nat.le_of_dvd (by omega) h1
  omega

lemma auxPad_dvd_lcm {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) :
    auxPad P ∣ (Finset.Ico 1 P).lcm id := by
  have hmod := auxPad_mod_four hP hP5
  set k := auxPad P / 2
  have heq : auxPad P = 2 * k := by omega
  have hk_odd : k % 2 = 1 := by omega
  have hk_cop : Nat.Coprime 2 k := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hk_lt : k < P := by have := auxPad_le P; omega
  have hk_pos : 1 ≤ k := by have := auxPad_ge P; omega
  rw [heq]
  exact hk_cop.mul_dvd_of_dvd_of_dvd
    (Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    (Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩))

/-- The largest prime factor of `p ^ a * d` (with `p.Prime`, `1 ≤ d < p`) is `≤ p`. -/
lemma prime_dvd_pow_mul_le {p a d q : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p)
    (hq : q.Prime) (hqdvd : q ∣ p ^ a * d) : q ≤ p := by
  rcases hq.dvd_mul.mp hqdvd with h1 | h2
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
  · exact le_of_lt (lt_of_le_of_lt (Nat.le_of_dvd (by omega) h2) hdp)

lemma prime_coprime_of_lt {p d : ℕ} (hp : p.Prime) (hd1 : 1 ≤ d) (hdp : d < p) :
    p.Coprime d := by
  rw [hp.coprime_iff_not_dvd]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Permutation data for Construction 3.1 at cutoff prime `P`. -/
abbrev PermData (P : ℕ) := ∀ p ∈ primesLt P, Equiv.Perm (Fin (p - 1))

/-- The early classes for a prime `p < P`, exponent `1 ≤ a ≤ maxExp P p`, and residue `r : Fin (p - 1)`. -/
def earlyClass (P : ℕ) (π : PermData P) (p : ℕ) (hp : p ∈ primesLt P) (a : ℕ)
    (r : Fin (p - 1)) : ℕ × ℕ :=
  let hp' : p.Prime := (Finset.mem_filter.mp hp).2
  let d : ℕ := if a = 1 then (π p hp r).1 + 1 else r.1 + 1
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hdp : d < p := by
    dsimp [d]; split_ifs
    · have := (π p hp r).2; omega
    · have := r.2; omega
  have hcop : (p ^ a).Coprime d := (prime_coprime_of_lt hp' hd1 hdp).pow_left a
  (p ^ a * d, crtResidue (p ^ a) d ((r.1 + 1) * p ^ (a - 1)) 0 hcop)

/-- The final classes for the cutoff prime `P` and residue `r : Fin P`. -/
def finalClass (P : ℕ) (hP : P.Prime) (hP5 : 5 ≤ P) (r : Fin P) : ℕ × ℕ :=
  let d : ℕ := if r.1 = 0 then auxPad P else r.1
  have hcop : P.Coprime d := by
    dsimp [d]; split_ifs with h0
    · exact auxPad_coprime hP hP5
    · exact prime_coprime_of_lt hP (by omega) r.2
  (P * d, crtResidue P d r.1 0 hcop)

/-- All early classes for a fixed prime `p < P`. -/
def earlyClassesForPrime (P : ℕ) (π : PermData P) (p : ℕ) (hp : p ∈ primesLt P) :
    Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (maxExp P p)).biUnion fun a =>
    Finset.univ.image (fun r : Fin (p - 1) => earlyClass P π p hp a r)

/-- All early classes across all primes `p < P`. -/
def earlyClasses (P : ℕ) (π : PermData P) : Finset (ℕ × ℕ) :=
  (primesLt P).attach.biUnion fun ⟨p, hp⟩ => earlyClassesForPrime P π p hp

/-- All final classes for prime `P`. -/
def finalClasses (P : ℕ) (hP : P.Prime) (hP5 : 5 ≤ P) : Finset (ℕ × ℕ) :=
  Finset.univ.image (finalClass P hP hP5)

/-- The complete minimal distinct covering system `S(P, π)` of Construction 3.1. -/
def systemOfPerm (P : ℕ) (hP : P.Prime) (hP5 : 5 ≤ P) (π : PermData P) : Finset (ℕ × ℕ) :=
  earlyClasses P π ∪ finalClasses P hP hP5

lemma earlyClass_valid_and_le {P x : ℕ} (hPx : P * (P + 3) ≤ x) (π : PermData P)
    {p : ℕ} (hp : p ∈ primesLt P) {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ maxExp P p)
    (r : Fin (p - 1)) :
    IsValidClass (earlyClass P π p hp a r) ∧ (earlyClass P π p hp a r).1 ≤ x := by
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  dsimp only [earlyClass, IsValidClass]
  set d : ℕ := if a = 1 then (π p hp r).1 + 1 else r.1 + 1
  have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
  have hdp : d < p := by
    dsimp [d]; split_ifs
    · have := (π p hp r).2; omega
    · have := r.2; omega
  have hpa_gt1 : 1 < p ^ a := by
    calc 1 < p := hp'.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp'.pos ha1
  have hpa_lt : p ^ a < P :=
    lt_of_le_of_lt (Nat.pow_le_pow_right hp'.pos ha2) (pow_maxExp_lt hp' hpP)
  have hm_gt1 : 1 < p ^ a * d := by nlinarith
  have hm_pos : 0 < p ^ a * d := by omega
  have hle_PP : p ^ a * d ≤ P * P := Nat.mul_le_mul (le_of_lt hpa_lt) (le_of_lt (lt_trans hdp hpP))
  refine ⟨⟨hm_gt1, crtResidue_lt _ hm_pos⟩, ?_⟩
  change p ^ a * d ≤ x
  nlinarith

lemma finalClass_valid_and_le {P x : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P)
    (hPx : P * (P + 3) ≤ x) (r : Fin P) :
    IsValidClass (finalClass P hP hP5 r) ∧ (finalClass P hP hP5 r).1 ≤ x := by
  dsimp only [finalClass, IsValidClass]
  set d : ℕ := if r.1 = 0 then auxPad P else r.1
  have hd1 : 1 ≤ d := by
    dsimp [d]; split_ifs
    · have := auxPad_ge P; omega
    · omega
  have hd_le : d ≤ P + 3 := by
    dsimp [d]; split_ifs
    · exact auxPad_le P
    · have := r.2; omega
  have hm_gt1 : 1 < P * d := by nlinarith [hP.one_lt]
  have hm_pos : 0 < P * d := by omega
  refine ⟨⟨hm_gt1, crtResidue_lt _ hm_pos⟩, ?_⟩
  change P * d ≤ x
  exact le_trans (Nat.mul_le_mul_left P hd_le) hPx

/-- Uniqueness of parameters from the modulus of an `earlyClass`. -/
lemma earlyClass_modulus_inj {P : ℕ} {π₁ π₂ : PermData P}
    {p₁ : ℕ} (hp₁ : p₁ ∈ primesLt P) {a₁ : ℕ} (ha₁ : 1 ≤ a₁) {r₁ : Fin (p₁ - 1)}
    {p₂ : ℕ} (hp₂ : p₂ ∈ primesLt P) {a₂ : ℕ} (ha₂ : 1 ≤ a₂) {r₂ : Fin (p₂ - 1)}
    (heq : (earlyClass P π₁ p₁ hp₁ a₁ r₁).1 = (earlyClass P π₂ p₂ hp₂ a₂ r₂).1) :
    p₁ = p₂ ∧ a₁ = a₂ ∧
      (if a₁ = 1 then (π₁ p₁ hp₁ r₁).1 + 1 else r₁.1 + 1) =
      (if a₂ = 1 then (π₂ p₂ hp₂ r₂).1 + 1 else r₂.1 + 1) := by
  have hp₁' : p₁.Prime := (Finset.mem_filter.mp hp₁).2
  have hp₂' : p₂.Prime := (Finset.mem_filter.mp hp₂).2
  dsimp only [earlyClass] at heq
  set d₁ : ℕ := if a₁ = 1 then (π₁ p₁ hp₁ r₁).1 + 1 else r₁.1 + 1
  set d₂ : ℕ := if a₂ = 1 then (π₂ p₂ hp₂ r₂).1 + 1 else r₂.1 + 1
  have hd₁1 : 1 ≤ d₁ := by dsimp [d₁]; split_ifs <;> omega
  have hd₁p : d₁ < p₁ := by
    dsimp [d₁]; split_ifs
    · have := (π₁ p₁ hp₁ r₁).2; omega
    · have := r₁.2; omega
  have hd₂1 : 1 ≤ d₂ := by dsimp [d₂]; split_ifs <;> omega
  have hd₂p : d₂ < p₂ := by
    dsimp [d₂]; split_ifs
    · have := (π₂ p₂ hp₂ r₂).2; omega
    · have := r₂.2; omega
  have hp1_dvd : p₁ ∣ p₂ ^ a₂ * d₂ := by
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) d₁
  have hp2_dvd : p₂ ∣ p₁ ^ a₁ * d₁ := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p₂ (by omega)) d₂
  have hle1 : p₁ ≤ p₂ := prime_dvd_pow_mul_le hp₂' hd₂1 hd₂p hp₁' hp1_dvd
  have hle2 : p₂ ≤ p₁ := prime_dvd_pow_mul_le hp₁' hd₁1 hd₁p hp₂' hp2_dvd
  have hp_eq : p₁ = p₂ := le_antisymm hle1 hle2
  subst hp_eq
  have hfac1 : (p₁ ^ a₁ * d₁).factorization p₁ = a₁ := by
    rw [Nat.factorization_mul (pow_pos hp₁'.pos a₁).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
      hp₁'.factorization_pow, Finsupp.single_eq_same]
    have hnd : ¬ p₁ ∣ d₁ := hp₁'.coprime_iff_not_dvd.mp (prime_coprime_of_lt hp₁' hd₁1 hd₁p)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have hfac2 : (p₁ ^ a₂ * d₂).factorization p₁ = a₂ := by
    rw [Nat.factorization_mul (pow_pos hp₁'.pos a₂).ne' (by omega), Finsupp.coe_add, Pi.add_apply,
      hp₁'.factorization_pow, Finsupp.single_eq_same]
    have hnd : ¬ p₁ ∣ d₂ := hp₁'.coprime_iff_not_dvd.mp (prime_coprime_of_lt hp₁' hd₂1 hd₂p)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  have ha_eq : a₁ = a₂ := by rw [← hfac1, heq, hfac2]
  subst ha_eq
  have hd_eq : d₁ = d₂ := mul_left_cancel₀ (pow_pos hp₁'.pos a₁).ne' heq
  exact ⟨rfl, rfl, hd_eq⟩

lemma earlyClass_modulus_ne_finalClass_modulus {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P)
    (π : PermData P) {p : ℕ} (hp : p ∈ primesLt P) {a : ℕ}
    (r₁ : Fin (p - 1)) (r₂ : Fin P) :
    (earlyClass P π p hp a r₁).1 ≠ (finalClass P hP hP5 r₂).1 := by
  intro heq
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  dsimp only [earlyClass, finalClass] at heq
  set d₁ : ℕ := if a = 1 then (π p hp r₁).1 + 1 else r₁.1 + 1
  have hd₁1 : 1 ≤ d₁ := by dsimp [d₁]; split_ifs <;> omega
  have hd₁p : d₁ < p := by
    dsimp [d₁]; split_ifs
    · have := (π p hp r₁).2; omega
    · have := r₁.2; omega
  have hP_dvd : P ∣ p ^ a * d₁ := by
    rw [heq]; exact dvd_mul_right P _
  have := prime_dvd_pow_mul_le hp' hd₁1 hd₁p hP hP_dvd
  omega

lemma systemOfPerm_distinct {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) (π : PermData P) :
    IsDistinctModuli (systemOfPerm P hP hP5 π) := by
  intro c₁ hc₁ c₂ hc₂ hmod
  simp only [systemOfPerm, Finset.mem_union] at hc₁ hc₂
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1 h2
    obtain ⟨p₁, hp₁, a₁, ⟨ha₁, _⟩, r₁, rfl⟩ := h1
    obtain ⟨p₂, hp₂, a₂, ⟨ha₂, _⟩, r₂, rfl⟩ := h2
    obtain ⟨hp_eq, ha_eq, hd_eq⟩ := earlyClass_modulus_inj hp₁ ha₁ hp₂ ha₂ hmod
    subst hp_eq; subst ha_eq
    have hr_eq : r₁ = r₂ := by
      split_ifs at hd_eq
      · exact (π p₁ hp₁).injective (Fin.ext (by omega))
      · exact Fin.ext (by omega)
    subst hr_eq; rfl
  · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1
    simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨p₁, hp₁, a₁, _, r₁, rfl⟩ := h1
    obtain ⟨r₂, rfl⟩ := h2
    exact absurd hmod (earlyClass_modulus_ne_finalClass_modulus hP hP5 π hp₁ r₁ r₂)
  · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h1
    simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h2
    obtain ⟨r₁, rfl⟩ := h1
    obtain ⟨p₂, hp₂, a₂, _, r₂, rfl⟩ := h2
    exact absurd hmod.symm (earlyClass_modulus_ne_finalClass_modulus hP hP5 π hp₂ r₂ r₁)
  · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨r₁, rfl⟩ := h1
    obtain ⟨r₂, rfl⟩ := h2
    dsimp only [finalClass] at hmod
    have hd_eq := mul_left_cancel₀ hP.ne_zero hmod
    have hr_eq : r₁ = r₂ := by
      split_ifs at hd_eq with h01 h02 h02
      · exact Fin.ext (by omega)
      · have := auxPad_ge P; have := r₂.2; omega
      · have := auxPad_ge P; have := r₁.2; omega
      · exact Fin.ext hd_eq
    subst hr_eq; rfl

/-- Helper: every `n : ℕ` is covered by `systemOfPerm P hP hP5 π`. -/
lemma systemOfPerm_covers_nat {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) (π : PermData P) (n : ℕ) :
    ∃ c ∈ systemOfPerm P hP hP5 π, InClass c (n : ℤ) := by
  classical
  set L : ℕ := (Finset.Ico 1 P).lcm id
  by_cases hL : L ∣ n
  · let r : Fin P := ⟨n % P, Nat.mod_lt n hP.pos⟩
    refine ⟨finalClass P hP hP5 r, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩), ?_⟩
    have hval := (finalClass_valid_and_le hP hP5 (le_refl (P * (P + 3))) r).1
    apply inClass_of_nat_modEq hval
    dsimp only [finalClass]
    set d : ℕ := if r.1 = 0 then auxPad P else r.1
    have hcop : P.Coprime d := by
      dsimp [d]; split_ifs with h0
      · exact auxPad_coprime hP hP5
      · exact prime_coprime_of_lt hP (by omega) r.2
    have hd_dvd_L : d ∣ L := by
      dsimp [d]; split_ifs with h0
      · exact auxPad_dvd_lcm hP hP5
      · exact Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨by omega, r.2⟩)
    have hmodP : n ≡ crtResidue P d r.1 0 hcop [MOD P] :=
      (Nat.mod_modEq n P).symm.trans (crtResidue_modEq_left hcop).symm
    have hmodd : n ≡ crtResidue P d r.1 0 hcop [MOD d] := by
      have h0 : n ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_trans hd_dvd_L hL)
      exact h0.trans (crtResidue_modEq_right hcop).symm
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodP, hmodd⟩
  · have hn_ne : n ≠ 0 := fun hn0 => hL (hn0 ▸ dvd_zero L)
    have hex_prime : ∃ p ∈ primesLt P, ∃ a, 1 ≤ a ∧ a ≤ maxExp P p ∧ ¬ (p ^ a ∣ n) := by
      by_contra hall
      push Not at hall
      apply hL
      apply Finset.lcm_dvd
      intro k hk
      rw [Finset.mem_Ico] at hk
      dsimp only [id]
      rw [← Nat.factorization_le_iff_dvd (by omega) hn_ne]
      intro p
      by_cases hpk : k.factorization p = 0
      · simp [hpk]
      · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpk)
        have ha1 : 1 ≤ k.factorization p := Nat.one_le_iff_ne_zero.mpr hpk
        have hpow_le : p ^ (k.factorization p) ≤ k :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
        have hpP : p < P := lt_of_le_of_lt (le_trans (Nat.le_self_pow (by omega) p) hpow_le) hk.2
        have hp_mem : p ∈ primesLt P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpP, hp⟩
        have ha2 : k.factorization p ≤ maxExp P p :=
          Nat.le_log_of_pow_le hp.one_lt (by omega)
        have hdvd := hall p hp_mem (k.factorization p) ha1 ha2
        exact (hp.pow_dvd_iff_le_factorization hn_ne).mp hdvd
    let badPrimes := (primesLt P).filter (fun p => ∃ a, 1 ≤ a ∧ a ≤ maxExp P p ∧ ¬ (p ^ a ∣ n))
    have hbad_ne : badPrimes.Nonempty := by
      obtain ⟨p, hp, ha⟩ := hex_prime
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, ha⟩⟩
    set p := badPrimes.min' hbad_ne
    have hp_bad : p ∈ badPrimes := Finset.min'_mem badPrimes hbad_ne
    have hp_mem : p ∈ primesLt P := (Finset.mem_filter.mp hp_bad).1
    have hp' : p.Prime := (Finset.mem_filter.mp hp_mem).2
    have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hex_a : ∃ a, 1 ≤ a ∧ a ≤ maxExp P p ∧ ¬ (p ^ a ∣ n) := (Finset.mem_filter.mp hp_bad).2
    let badExps := (Finset.Icc 1 (maxExp P p)).filter (fun a => ¬ (p ^ a ∣ n))
    have hbadE_ne : badExps.Nonempty := by
      obtain ⟨a, ha1, ha2, hnd⟩ := hex_a
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, hnd⟩⟩
    set a := badExps.min' hbadE_ne
    have ha_bad : a ∈ badExps := Finset.min'_mem badExps hbadE_ne
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_bad).1).1
    have ha2 : a ≤ maxExp P p := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_bad).1).2
    have ha_ndvd : ¬ (p ^ a ∣ n) := (Finset.mem_filter.mp ha_bad).2
    have ha_prev_dvd : p ^ (a - 1) ∣ n := by
      by_cases ha_eq1 : a = 1
      · simp [ha_eq1]
      · by_contra hnd
        have hmem : a - 1 ∈ badExps :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnd⟩
        have := Finset.min'_le badExps (a - 1) hmem
        omega
    obtain ⟨q, hq_eq⟩ := ha_prev_dvd
    have hq_ndvd : ¬ (p ∣ q) := by
      intro hdiv
      apply ha_ndvd
      obtain ⟨t, rfl⟩ := hdiv
      refine ⟨t, ?_⟩
      rw [hq_eq]
      have : p ^ a = p ^ (a - 1) * p := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      rw [this]; ring
    have hr0_pos : 0 < q % p := Nat.pos_of_ne_zero (fun h0 => hq_ndvd (Nat.dvd_of_mod_eq_zero h0))
    have hr0_lt : q % p < p := Nat.mod_lt q hp'.pos
    let r : Fin (p - 1) := ⟨q % p - 1, by omega⟩
    refine ⟨earlyClass P π p hp_mem a r, Finset.mem_union_left _ ?_, ?_⟩
    · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists]
      exact ⟨p, hp_mem, a, ⟨ha1, ha2⟩, r, rfl⟩
    · have hval := (earlyClass_valid_and_le (le_refl (P * (P + 3))) π hp_mem ha1 ha2 r).1
      apply inClass_of_nat_modEq hval
      dsimp only [earlyClass]
      set d : ℕ := if a = 1 then (π p hp_mem r).1 + 1 else r.1 + 1
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hdp : d < p := by
        dsimp [d]; split_ifs
        · have := (π p hp_mem r).2; omega
        · have := r.2; omega
      have hcop : (p ^ a).Coprime d := (prime_coprime_of_lt hp' hd1 hdp).pow_left a
      have hd_dvd_n : d ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (by omega) hn_ne]
        intro q'
        by_cases hq'd : d.factorization q' = 0
        · simp [hq'd]
        · have hq' : q'.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq'd)
          have hb1 : 1 ≤ d.factorization q' := Nat.one_le_iff_ne_zero.mpr hq'd
          have hpow_le : q' ^ (d.factorization q') ≤ d :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d q')
          have hq'_lt_p : q' < p :=
            lt_of_le_of_lt (le_trans (Nat.le_self_pow (by omega) q') hpow_le) hdp
          have hq'_mem : q' ∈ primesLt P :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hq'_lt_p hpP), hq'⟩
          have hb2 : d.factorization q' ≤ maxExp P q' :=
            Nat.le_log_of_pow_le hq'.one_lt (by omega)
          have hq'_good : q' ^ (d.factorization q') ∣ n := by
            by_contra hnd
            have hmem : q' ∈ badPrimes :=
              Finset.mem_filter.mpr ⟨hq'_mem, ⟨d.factorization q', hb1, hb2, hnd⟩⟩
            have := Finset.min'_le badPrimes q' hmem
            omega
          exact (hq'.pow_dvd_iff_le_factorization hn_ne).mp hq'_good
      have hmod_pa : n ≡ (r.1 + 1) * p ^ (a - 1) [MOD p ^ a] := by
        have hr_eq : r.1 + 1 = q % p := by dsimp [r]; omega
        rw [hr_eq, hq_eq, mul_comm (p ^ (a - 1)) q]
        have hpa_eq : p ^ a = p * p ^ (a - 1) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpa_eq, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
      have hmod_left : n ≡ crtResidue (p ^ a) d ((r.1 + 1) * p ^ (a - 1)) 0 hcop [MOD p ^ a] :=
        hmod_pa.trans (crtResidue_modEq_left hcop).symm
      have hmod_right : n ≡ crtResidue (p ^ a) d ((r.1 + 1) * p ^ (a - 1)) 0 hcop [MOD d] :=
        (Nat.modEq_zero_iff_dvd.mpr hd_dvd_n).trans (crtResidue_modEq_right hcop).symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_left, hmod_right⟩

lemma systemOfPerm_covering {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) (π : PermData P) :
    IsCovering (systemOfPerm P hP hP5 π) := by
  intro z
  set L : ℕ := (Finset.Ico 1 P).lcm id
  have hL_pos : 0 < L := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨k, hk, hk0⟩ := h0
    rw [Finset.mem_Ico] at hk; simp at hk0; omega
  set M : ℕ := L * P
  have hM_pos : 0 < M := Nat.mul_pos hL_pos hP.pos
  let n : ℕ := (z % (M : ℤ)).toNat
  have hn_cast : (n : ℤ) = z % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
  obtain ⟨c, hcS, hcin⟩ := systemOfPerm_covers_nat hP hP5 π n
  refine ⟨c, hcS, ?_⟩
  have hval : IsValidClass c := by
    simp only [systemOfPerm, Finset.mem_union] at hcS
    rcases hcS with h1 | h2
    · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1
      obtain ⟨p, hp, a, ⟨ha1, ha2⟩, r, rfl⟩ := h1
      exact (earlyClass_valid_and_le (le_refl (P * (P + 3))) π hp ha1 ha2 r).1
    · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
      obtain ⟨r, rfl⟩ := h2
      exact (finalClass_valid_and_le hP hP5 (le_refl (P * (P + 3))) r).1
  have hc_dvd_M : c.1 ∣ M := by
    simp only [systemOfPerm, Finset.mem_union] at hcS
    rcases hcS with h1 | h2
    · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
        true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1
      obtain ⟨p, hp, a, ⟨ha1, ha2⟩, r, rfl⟩ := h1
      have hp' : p.Prime := (Finset.mem_filter.mp hp).2
      have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      dsimp only [earlyClass]
      set d : ℕ := if a = 1 then (π p hp r).1 + 1 else r.1 + 1
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hdp : d < p := by
        dsimp [d]; split_ifs
        · have := (π p hp r).2; omega
        · have := r.2; omega
      have hcop : (p ^ a).Coprime d := (prime_coprime_of_lt hp' hd1 hdp).pow_left a
      have hpa_lt : p ^ a < P :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hp'.pos ha2) (pow_maxExp_lt hp' hpP)
      have hpa_dvd : p ^ a ∣ L := Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨Nat.one_le_pow a p hp'.pos, hpa_lt⟩)
      have hd_dvd : d ∣ L := Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨hd1, lt_trans hdp hpP⟩)
      exact dvd_mul_of_dvd_left (hcop.mul_dvd_of_dvd_of_dvd hpa_dvd hd_dvd) P
    · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
      obtain ⟨r, rfl⟩ := h2
      dsimp only [finalClass]
      set d : ℕ := if r.1 = 0 then auxPad P else r.1
      have hd_dvd : d ∣ L := by
        dsimp [d]; split_ifs with h0
        · exact auxPad_dvd_lcm hP hP5
        · exact Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨by omega, r.2⟩)
      rw [mul_comm]
      exact Nat.mul_dvd_mul hd_dvd (dvd_refl P)
  rw [inClass_iff_modEq hval] at hcin ⊢
  have hz_mod : z ≡ (n : ℤ) [ZMOD (c.1 : ℤ)] := by
    rw [hn_cast]
    exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hc_dvd_M) (Int.mod_modEq z (M : ℤ))).symm
  exact hz_mod.trans hcin

/-- Minimality of `systemOfPerm P hP hP5 π`: every class has a private natural number via CRT. -/
lemma systemOfPerm_minimal {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) (π : PermData P) :
    IsMinimalCovering (systemOfPerm P hP hP5 π) := by
  classical
  rw [isMinimalCovering_iff_private]
  refine ⟨systemOfPerm_covering hP hP5 π, fun c hc => ?_⟩
  let Q : Finset ℕ := insert P (primesLt P)
  let sMod : ℕ → ℕ := fun q => if q = P then P else q ^ maxExp P q
  have hsMod_cop : Q.toList.Pairwise (Function.onFun Nat.Coprime sMod) := by
    apply List.Pairwise.imp_of_mem _ Q.nodup_toList
    intro q₁ q₂ hq₁ hq₂ hne
    rw [Finset.mem_toList] at hq₁ hq₂
    have hq₁' : q₁.Prime := by
      rcases Finset.mem_insert.mp hq₁ with rfl | h
      · exact hP
      · exact (Finset.mem_filter.mp h).2
    have hq₂' : q₂.Prime := by
      rcases Finset.mem_insert.mp hq₂ with rfl | h
      · exact hP
      · exact (Finset.mem_filter.mp h).2
    have hcop_q : q₁.Coprime q₂ := (Nat.coprime_primes hq₁' hq₂').mpr hne
    dsimp [Function.onFun, sMod]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [← h1]; exact hcop_q.pow_right _
    · rw [← h2]; exact hcop_q.pow_left _
    · exact hcop_q.pow _ _
  simp only [systemOfPerm, Finset.mem_union] at hc
  rcases hc with h1 | h2
  · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1
    obtain ⟨p, hp, a, ⟨ha1, ha2⟩, r, rfl⟩ := h1
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    let aVal : ℕ → ℕ := fun q =>
      if q = P then p ^ a
      else if q = p then (r.1 + 1) * p ^ (a - 1)
      else 0
    obtain ⟨z, hz⟩ := Nat.chineseRemainderOfList aVal sMod Q.toList hsMod_cop
    have hz_P : z ≡ p ^ a [MOD P] := by
      have h := hz P (Finset.mem_toList.mpr (Finset.mem_insert_self P _))
      simpa [aVal, sMod] using h
    have hz_p : z ≡ (r.1 + 1) * p ^ (a - 1) [MOD p ^ maxExp P p] := by
      have h := hz p (Finset.mem_toList.mpr (Finset.mem_insert_of_mem hp))
      have hpne : p ≠ P := ne_of_lt hpP
      simpa [aVal, sMod, hpne] using h
    have hz_other : ∀ q ∈ primesLt P, q ≠ p → z ≡ 0 [MOD q ^ maxExp P q] := by
      intro q hq hqp
      have h := hz q (Finset.mem_toList.mpr (Finset.mem_insert_of_mem hq))
      have hqP : q ≠ P := ne_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      simpa [aVal, sMod, hqP, hqp] using h
    have hdvd_cop_p : ∀ d, 1 ≤ d → d < P → p.Coprime d → d ∣ z := by
      intro d hd1 hdP hcopd
      by_cases hz0 : z = 0
      · exact hz0 ▸ dvd_zero d
      · rw [← Nat.factorization_le_iff_dvd (by omega) hz0]
        intro q
        by_cases hqd : d.factorization q = 0
        · simp [hqd]
        · have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hqd)
          have hb1 : 1 ≤ d.factorization q := Nat.one_le_iff_ne_zero.mpr hqd
          have hpow_le : q ^ (d.factorization q) ≤ d :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d q)
          have hqP : q < P := lt_of_le_of_lt (le_trans (Nat.le_self_pow (by omega) q) hpow_le) hdP
          have hq_mem : q ∈ primesLt P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqP, hq'⟩
          have hqp : q ≠ p := by
            intro h; subst h
            have : q ∣ d := Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hqd)
            exact (hp'.coprime_iff_not_dvd.mp hcopd) this
          have hb2 : d.factorization q ≤ maxExp P q := Nat.le_log_of_pow_le hq'.one_lt (by omega)
          have hzd : q ^ maxExp P q ∣ z := Nat.modEq_zero_iff_dvd.mp (hz_other q hq_mem hqp)
          exact (hq'.pow_dvd_iff_le_factorization hz0).mp (dvd_trans (Nat.pow_dvd_pow q hb2) hzd)
    have hpa_mod : z ≡ (r.1 + 1) * p ^ (a - 1) [MOD p ^ a] :=
      Nat.ModEq.of_dvd (Nat.pow_dvd_pow p ha2) hz_p
    have hpa_ndvd : ¬ (p ^ a ∣ z) := by
      intro hdiv
      have h0 : (r.1 + 1) * p ^ (a - 1) ≡ 0 [MOD p ^ a] :=
        hpa_mod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)
      have hdv := Nat.modEq_zero_iff_dvd.mp h0
      have hpa_eq : p ^ a = p * p ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpa_eq] at hdv
      have hp_dvd_r : p ∣ r.1 + 1 := (Nat.mul_dvd_mul_iff_right (pow_pos hp'.pos _)).mp hdv
      have := Nat.le_of_dvd (by omega) hp_dvd_r
      have := r.2; omega
    refine ⟨(z : ℤ), ?_, ?_⟩
    · have hval := (earlyClass_valid_and_le (le_refl (P * (P + 3))) π hp ha1 ha2 r).1
      apply inClass_of_nat_modEq hval
      dsimp only [earlyClass]
      set d : ℕ := if a = 1 then (π p hp r).1 + 1 else r.1 + 1
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hdp : d < p := by
        dsimp [d]; split_ifs
        · have := (π p hp r).2; omega
        · have := r.2; omega
      have hcop : (p ^ a).Coprime d := (prime_coprime_of_lt hp' hd1 hdp).pow_left a
      have hd_dvd : d ∣ z := hdvd_cop_p d hd1 (lt_trans hdp hpP) (prime_coprime_of_lt hp' hd1 hdp)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨hpa_mod.trans (crtResidue_modEq_left hcop).symm,
         (Nat.modEq_zero_iff_dvd.mpr hd_dvd).trans (crtResidue_modEq_right hcop).symm⟩
    · intro c' hc' hne hin'
      simp only [systemOfPerm, Finset.mem_union] at hc'
      rcases hc' with h1' | h2'
      · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1'
        obtain ⟨p', hp', a', ⟨ha1', ha2'⟩, r', rfl⟩ := h1'
        have hp'_prime : p'.Prime := (Finset.mem_filter.mp hp').2
        have hval' := (earlyClass_valid_and_le (le_refl (P * (P + 3))) π hp' ha1' ha2' r').1
        have hmod' := nat_modEq_of_inClass hval' hin'
        dsimp only [earlyClass] at hmod'
        have hmod_pa' : z ≡ (r'.1 + 1) * p' ^ (a' - 1) [MOD p' ^ a'] :=
          (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod').trans (crtResidue_modEq_left _)
        by_cases hpp' : p' = p
        · subst hpp'
          by_cases haa' : a' = a
          · subst haa'
            have hr_mod : (r.1 + 1) * p' ^ (a' - 1) ≡ (r'.1 + 1) * p' ^ (a' - 1) [MOD p' ^ a'] :=
              hpa_mod.symm.trans hmod_pa'
            have hpa_eq : p' ^ a' = p' * p' ^ (a' - 1) := by
              conv_lhs => rw [show a' = (a' - 1) + 1 by omega, pow_succ, mul_comm]
            rw [hpa_eq, Nat.ModEq, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hr_mod
            have hr_eq_mod : (r.1 + 1) % p' = (r'.1 + 1) % p' :=
              mul_right_cancel₀ (pow_pos hp'_prime.pos _).ne' hr_mod
            rw [Nat.mod_eq_of_lt (show r.1 + 1 < p' by have := r.2; omega),
              Nat.mod_eq_of_lt (show r'.1 + 1 < p' by have := r'.2; omega)] at hr_eq_mod
            have hr_eq : r' = r := Fin.ext (by omega)
            subst hr_eq; exact hne rfl
          · rcases lt_or_gt_of_ne haa' with hlt | hgt
            · have hpa'_dvd_z : p' ^ a' ∣ z := by
                have h1 : p' ^ a' ∣ p' ^ (a - 1) := Nat.pow_dvd_pow p' (by omega)
                have h2 : p' ^ (a - 1) ∣ z := by
                  have h3 := Nat.ModEq.of_dvd (Nat.pow_dvd_pow p' (by omega : a - 1 ≤ a)) hpa_mod
                  exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
                exact dvd_trans h1 h2
              have h0 := hmod_pa'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa'_dvd_z)
              have hdv := Nat.modEq_zero_iff_dvd.mp h0
              have hpa'_eq : p' ^ a' = p' * p' ^ (a' - 1) := by
                conv_lhs => rw [show a' = (a' - 1) + 1 by omega, pow_succ, mul_comm]
              rw [hpa'_eq] at hdv
              have hp_dvd : p' ∣ r'.1 + 1 := (Nat.mul_dvd_mul_iff_right (pow_pos hp'_prime.pos _)).mp hdv
              have := Nat.le_of_dvd (by omega) hp_dvd; have := r'.2; omega
            · have hpa_dvd : p' ^ a ∣ p' ^ (a' - 1) := Nat.pow_dvd_pow p' (by omega)
              have hpa_dvd_pa' : p' ^ a ∣ p' ^ a' := Nat.pow_dvd_pow p' (by omega)
              have h0 : z ≡ 0 [MOD p' ^ a] :=
                (Nat.ModEq.of_dvd hpa_dvd_pa' hmod_pa').trans
                  (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpa_dvd _))
              exact hpa_ndvd (Nat.modEq_zero_iff_dvd.mp h0)
        · have hpa'_dvd_z : p' ^ a' ∣ z :=
            dvd_trans (Nat.pow_dvd_pow p' ha2') (Nat.modEq_zero_iff_dvd.mp (hz_other p' hp' hpp'))
          have h0 := hmod_pa'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa'_dvd_z)
          have hdv := Nat.modEq_zero_iff_dvd.mp h0
          have hpa'_eq : p' ^ a' = p' * p' ^ (a' - 1) := by
            conv_lhs => rw [show a' = (a' - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpa'_eq] at hdv
          have hp'_dvd : p' ∣ r'.1 + 1 := (Nat.mul_dvd_mul_iff_right (pow_pos hp'_prime.pos _)).mp hdv
          have := Nat.le_of_dvd (by omega) hp'_dvd; have := r'.2; omega
      · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2'
        obtain ⟨r', rfl⟩ := h2'
        have hval' := (finalClass_valid_and_le hP hP5 (le_refl (P * (P + 3))) r').1
        have hmod' := nat_modEq_of_inClass hval' hin'
        dsimp only [finalClass] at hmod'
        have hmod_P' : z ≡ r'.1 [MOD P] :=
          (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod').trans (crtResidue_modEq_left _)
        have hpa_lt_P : p ^ a < P :=
          lt_of_le_of_lt (Nat.pow_le_pow_right hp'.pos ha2) (pow_maxExp_lt hp' hpP)
        have hr'_eq : r'.1 = p ^ a := by
          have h12 : p ^ a ≡ r'.1 [MOD P] := hz_P.symm.trans hmod_P'
          rw [Nat.ModEq, Nat.mod_eq_of_lt hpa_lt_P, Nat.mod_eq_of_lt r'.2] at h12
          exact h12.symm
        have hr'_ne0 : r'.1 ≠ 0 := by rw [hr'_eq]; exact (pow_pos hp'.pos a).ne'
        have hd_dvd_z : (if r'.1 = 0 then auxPad P else r'.1) ∣ z := by
          have hmod_d' : z ≡ 0 [MOD (if r'.1 = 0 then auxPad P else r'.1)] :=
            (Nat.ModEq.of_dvd (dvd_mul_left _ _) hmod').trans (crtResidue_modEq_right _)
          exact Nat.modEq_zero_iff_dvd.mp hmod_d'
        split_ifs at hd_dvd_z with h0
        · exact absurd h0 hr'_ne0
        · rw [hr'_eq] at hd_dvd_z
          exact hpa_ndvd hd_dvd_z
  · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨r, rfl⟩ := h2
    let aVal : ℕ → ℕ := fun q => if q = P then r.1 else 0
    obtain ⟨z, hz⟩ := Nat.chineseRemainderOfList aVal sMod Q.toList hsMod_cop
    have hz_P : z ≡ r.1 [MOD P] := by
      have h := hz P (Finset.mem_toList.mpr (Finset.mem_insert_self P _))
      simpa [aVal, sMod] using h
    have hz_other : ∀ q ∈ primesLt P, z ≡ 0 [MOD q ^ maxExp P q] := by
      intro q hq
      have h := hz q (Finset.mem_toList.mpr (Finset.mem_insert_of_mem hq))
      have hqP : q ≠ P := ne_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
      simpa [aVal, sMod, hqP] using h
    have hL_dvd_z : (Finset.Ico 1 P).lcm id ∣ z := by
      by_cases hz0 : z = 0
      · exact hz0 ▸ dvd_zero _
      · apply Finset.lcm_dvd
        intro k hk
        rw [Finset.mem_Ico] at hk
        dsimp only [id]
        rw [← Nat.factorization_le_iff_dvd (by omega) hz0]
        intro q
        by_cases hqk : k.factorization q = 0
        · simp [hqk]
        · have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hqk)
          have hb1 : 1 ≤ k.factorization q := Nat.one_le_iff_ne_zero.mpr hqk
          have hpow_le : q ^ (k.factorization q) ≤ k :=
            Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k q)
          have hqP : q < P := lt_of_le_of_lt (le_trans (Nat.le_self_pow (by omega) q) hpow_le) hk.2
          have hq_mem : q ∈ primesLt P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqP, hq'⟩
          have hb2 : k.factorization q ≤ maxExp P q := Nat.le_log_of_pow_le hq'.one_lt (by omega)
          have hzd : q ^ maxExp P q ∣ z := Nat.modEq_zero_iff_dvd.mp (hz_other q hq_mem)
          exact (hq'.pow_dvd_iff_le_factorization hz0).mp (dvd_trans (Nat.pow_dvd_pow q hb2) hzd)
    refine ⟨(z : ℤ), ?_, ?_⟩
    · have hval := (finalClass_valid_and_le hP hP5 (le_refl (P * (P + 3))) r).1
      apply inClass_of_nat_modEq hval
      dsimp only [finalClass]
      set d : ℕ := if r.1 = 0 then auxPad P else r.1
      have hcop : P.Coprime d := by
        dsimp [d]; split_ifs with h0
        · exact auxPad_coprime hP hP5
        · exact prime_coprime_of_lt hP (by omega) r.2
      have hd_dvd : d ∣ z := by
        refine dvd_trans ?_ hL_dvd_z
        dsimp [d]; split_ifs with h0
        · exact auxPad_dvd_lcm hP hP5
        · exact Finset.dvd_lcm (Finset.mem_Ico.mpr ⟨by omega, r.2⟩)
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
        ⟨hz_P.trans (crtResidue_modEq_left hcop).symm,
         (Nat.modEq_zero_iff_dvd.mpr hd_dvd).trans (crtResidue_modEq_right hcop).symm⟩
    · intro c' hc' hne hin'
      simp only [systemOfPerm, Finset.mem_union] at hc'
      rcases hc' with h1' | h2'
      · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1'
        obtain ⟨p', hp', a', ⟨ha1', ha2'⟩, r', rfl⟩ := h1'
        have hp'_prime : p'.Prime := (Finset.mem_filter.mp hp').2
        have hval' := (earlyClass_valid_and_le (le_refl (P * (P + 3))) π hp' ha1' ha2' r').1
        have hmod' := nat_modEq_of_inClass hval' hin'
        dsimp only [earlyClass] at hmod'
        have hmod_pa' : z ≡ (r'.1 + 1) * p' ^ (a' - 1) [MOD p' ^ a'] :=
          (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod').trans (crtResidue_modEq_left _)
        have hpa'_dvd_z : p' ^ a' ∣ z :=
          dvd_trans (Nat.pow_dvd_pow p' ha2') (Nat.modEq_zero_iff_dvd.mp (hz_other p' hp'))
        have h0 := hmod_pa'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa'_dvd_z)
        have hdv := Nat.modEq_zero_iff_dvd.mp h0
        have hpa'_eq : p' ^ a' = p' * p' ^ (a' - 1) := by
          conv_lhs => rw [show a' = (a' - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpa'_eq] at hdv
        have hp'_dvd : p' ∣ r'.1 + 1 := (Nat.mul_dvd_mul_iff_right (pow_pos hp'_prime.pos _)).mp hdv
        have := Nat.le_of_dvd (by omega) hp'_dvd; have := r'.2; omega
      · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2'
        obtain ⟨r', rfl⟩ := h2'
        have hval' := (finalClass_valid_and_le hP hP5 (le_refl (P * (P + 3))) r').1
        have hmod' := nat_modEq_of_inClass hval' hin'
        dsimp only [finalClass] at hmod'
        have hmod_P' : z ≡ r'.1 [MOD P] :=
          (Nat.ModEq.of_dvd (dvd_mul_right _ _) hmod').trans (crtResidue_modEq_left _)
        have h12 : r.1 ≡ r'.1 [MOD P] := hz_P.symm.trans hmod_P'
        rw [Nat.ModEq, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at h12
        have : r' = r := Fin.ext h12.symm
        subst this; exact hne rfl

lemma systemOfPerm_mem_coveringSystemsUpTo {P x : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P)
    (hPx : P * (P + 3) ≤ x) (π : PermData P) :
    systemOfPerm P hP hP5 π ∈ coveringSystemsUpTo x := by
  rw [mem_coveringSystemsUpTo]
  refine ⟨?_, systemOfPerm_distinct hP hP5 π, systemOfPerm_minimal hP hP5 π⟩
  intro c hc
  simp only [systemOfPerm, Finset.mem_union] at hc
  rcases hc with h1 | h2
  · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h1
    obtain ⟨p, hp, a, ⟨ha1, ha2⟩, r, rfl⟩ := h1
    exact earlyClass_valid_and_le hPx π hp ha1 ha2 r
  · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨r, rfl⟩ := h2
    exact finalClass_valid_and_le hP hP5 hPx r

lemma systemOfPerm_injective {P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P) :
    Function.Injective (systemOfPerm P hP hP5) := by
  intro π₁ π₂ heq
  funext p hp
  ext r
  have hp' : p.Prime := (Finset.mem_filter.mp hp).2
  have hpP : p < P := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have h1_le : 1 ≤ maxExp P p := one_le_maxExp hp' hpP
  have hmem1 : earlyClass P π₁ p hp 1 r ∈ systemOfPerm P hP hP5 π₂ := by
    rw [← heq]
    refine Finset.mem_union_left _ ?_
    simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists]
    exact ⟨p, hp, 1, ⟨le_refl 1, h1_le⟩, r, rfl⟩
  simp only [systemOfPerm, Finset.mem_union] at hmem1
  rcases hmem1 with h2 | h2
  · simp only [earlyClasses, earlyClassesForPrime, Finset.mem_biUnion, Finset.mem_attach,
      true_and, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, Subtype.exists] at h2
    obtain ⟨p₂, hp₂, a₂, ⟨ha₂, _⟩, r₂, hc_eq⟩ := h2
    have hmod_eq : (earlyClass P π₂ p₂ hp₂ a₂ r₂).1 = (earlyClass P π₁ p hp 1 r).1 :=
      congrArg Prod.fst hc_eq
    obtain ⟨hp_eq, ha_eq, hd_eq⟩ := earlyClass_modulus_inj hp₂ ha₂ hp (le_refl 1) hmod_eq
    subst hp_eq; subst ha_eq
    have hres_eq : (earlyClass P π₂ p₂ hp₂ 1 r₂).2 = (earlyClass P π₁ p₂ hp₂ 1 r).2 :=
      congrArg Prod.snd hc_eq
    have hmod1 : (earlyClass P π₁ p₂ hp₂ 1 r).2 ≡ r.1 + 1 [MOD p₂] := by
      have := crtResidue_modEq_left (a₁ := (r.1 + 1) * p₂ ^ (1 - 1))
        (a₂ := 0) (m₁ := p₂ ^ 1) (m₂ := if (1 : ℕ) = 1 then (π₁ p₂ hp₂ r).1 + 1 else r.1 + 1)
        (by
          have hd1 : 1 ≤ (π₁ p₂ hp₂ r).1 + 1 := by omega
          have hdp : (π₁ p₂ hp₂ r).1 + 1 < p₂ := by have := (π₁ p₂ hp₂ r).2; omega
          simpa using (prime_coprime_of_lt hp' hd1 hdp).pow_left 1)
      simpa [earlyClass] using this
    have hmod2 : (earlyClass P π₂ p₂ hp₂ 1 r₂).2 ≡ r₂.1 + 1 [MOD p₂] := by
      have := crtResidue_modEq_left (a₁ := (r₂.1 + 1) * p₂ ^ (1 - 1))
        (a₂ := 0) (m₁ := p₂ ^ 1) (m₂ := if (1 : ℕ) = 1 then (π₂ p₂ hp₂ r₂).1 + 1 else r₂.1 + 1)
        (by
          have hd1 : 1 ≤ (π₂ p₂ hp₂ r₂).1 + 1 := by omega
          have hdp : (π₂ p₂ hp₂ r₂).1 + 1 < p₂ := by have := (π₂ p₂ hp₂ r₂).2; omega
          simpa using (prime_coprime_of_lt hp' hd1 hdp).pow_left 1)
      simpa [earlyClass] using this
    have hr12 : r₂.1 + 1 ≡ r.1 + 1 [MOD p₂] := by
      rw [← hres_eq] at hmod1
      exact hmod2.symm.trans hmod1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by have := r₂.2; omega),
      Nat.mod_eq_of_lt (by have := r.2; omega)] at hr12
    have hr_eq : r₂ = r := Fin.ext (by omega)
    subst hr_eq
    simp only [↓reduceIte] at hd_eq
    omega
  · simp only [finalClasses, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨r₂, hc_eq⟩ := h2
    exact absurd (congrArg Prod.fst hc_eq).symm
      (earlyClass_modulus_ne_finalClass_modulus hP hP5 π₁ hp r r₂)

/-- **Explicit Lower Bound** (Martins 2026, Theorem 1.2 / Construction 3.1):
For every `x : ℕ` and every prime `P ≥ 5` with `P * (P + 3) ≤ x`,
`∏_{p < P, p prime} (p - 1)! ≤ F(x)`. -/
theorem F_ge_prod_prime_fact {x P : ℕ} (hP : P.Prime) (hP5 : 5 ≤ P)
    (hPx : P * (P + 3) ≤ x) :
    ∏ p ∈ primesLt P, (p - 1).factorial ≤ F x := by
  classical
  let α := ∀ p : primesLt P, Equiv.Perm (Fin (p.1 - 1))
  let toPerm : α → PermData P := fun π p hp => π ⟨p, hp⟩
  have htoPerm_inj : Function.Injective toPerm := by
    intro π₁ π₂ h
    funext ⟨p, hp⟩
    exact congrFun (congrFun h p) hp
  let g : α → coveringSystemsUpTo x := fun π =>
    ⟨systemOfPerm P hP hP5 (toPerm π), systemOfPerm_mem_coveringSystemsUpTo hP hP5 hPx (toPerm π)⟩
  have hginj : Function.Injective g := fun π₁ π₂ h =>
    htoPerm_inj (systemOfPerm_injective hP hP5 (congrArg Subtype.val h))
  calc
    ∏ p ∈ primesLt P, (p - 1).factorial
        = ∏ p : primesLt P, (p.1 - 1).factorial := (Finset.prod_coe_sort _ _).symm
    _ = ∏ p : primesLt P, Fintype.card (Equiv.Perm (Fin (p.1 - 1))) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Fintype.card_perm, Fintype.card_fin]
    _ = Fintype.card α := (Fintype.card_pi).symm
    _ ≤ Fintype.card (coveringSystemsUpTo x) := Fintype.card_le_of_injective g hginj
    _ = F x := Fintype.card_coe _

/-! ## Section 4: Elementary Chebyshev Prime Bound & Asymptotic Resolution of Erdős #1188 -/

/-- Elementary lower bound on the number of primes `< 2 * m + 1` via `centralBinom m`. -/
lemma centralBinom_le_pow_primesLt (m : ℕ) (hm : 1 ≤ m) :
    m.centralBinom ≤ (2 * m) ^ (primesLt (2 * m + 1)).card := by
  have hpos : 0 < m.centralBinom := Nat.centralBinom_pos m
  rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
  have hsupp : m.centralBinom.primeFactors ⊆ primesLt (2 * m + 1) := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ m.centralBinom := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ 2 * m := by
      have h1 : p ^ (m.centralBinom.factorization p) ≤ 2 * m := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le (by omega)
      have h2 : 1 ≤ m.centralBinom.factorization p :=
        (hp'.dvd_iff_one_le_factorization hpos.ne').mp hdvd
      exact le_trans (Nat.le_self_pow (by omega) p) h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'⟩
  calc
    ∏ p ∈ m.centralBinom.primeFactors, p ^ (m.centralBinom.factorization p)
        ≤ ∏ _p ∈ m.centralBinom.primeFactors, (2 * m) := by
      refine Finset.prod_le_prod' fun p _ => ?_
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    _ = (2 * m) ^ m.centralBinom.primeFactors.card := Finset.prod_const (2 * m)
    _ ≤ (2 * m) ^ (primesLt (2 * m + 1)).card :=
      Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsupp)

/-- Elementary lower bound `2^(k - 1) ≤ k!` for all `k ≥ 1`. -/
lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    simp only [Nat.factorial_succ]
    calc
      2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih

/-- For any finite set `S : Finset ℕ`, `S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x`. -/
lemma sum_ge_choose_two (S : Finset ℕ) :
    S.card * (S.card - 1) ≤ 2 * ∑ x ∈ S, x := by
  classical
  induction hN : S.card generalizing S with
  | zero => simp
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set M := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    have hM_ge : n ≤ M := by
      have hsub : S ⊆ Finset.range (M + 1) := by
        intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range, hN] at hc
      omega
    have hcard_erase : (S.erase M).card = n := by
      rw [Finset.card_erase_of_mem hM_mem, hN]; simp
    have hih := ih (S.erase M) hcard_erase
    have hsum : ∑ x ∈ S, x = M + ∑ x ∈ S.erase M, x := by
      rw [← Finset.add_sum_erase S (fun x => x) hM_mem]
    rw [hsum]
    have : (n + 1) * n = n * (n - 1) + 2 * n := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Lower bound on `∏ p ∈ primesLt P, (p - 1)!` in terms of `N = (primesLt P).card`. -/
lemma prod_prime_fact_ge_two_pow (P : ℕ) :
    2 ^ ((primesLt P).card * ((primesLt P).card - 1) / 2 - 2 * (primesLt P).card) ≤
      ∏ p ∈ primesLt P, (p - 1).factorial := by
  have h1 : ∏ p ∈ primesLt P, 2 ^ (p - 2) ≤ ∏ p ∈ primesLt P, (p - 1).factorial := by
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hp'.two_le
    simpa [Nat.sub_sub] using two_pow_pred_le_factorial (p - 1) (by omega)
  rw [Finset.prod_pow_eq_pow_sum] at h1
  refine le_trans (Nat.pow_le_pow_right (by omega) ?_) h1
  have hsum_ge := sum_ge_choose_two (primesLt P)
  have hsum_sub : ∑ p ∈ primesLt P, p ≤ (∑ p ∈ primesLt P, (p - 2)) + 2 * (primesLt P).card := by
    calc
      ∑ p ∈ primesLt P, p ≤ ∑ p ∈ primesLt P, ((p - 2) + 2) := by
        apply Finset.sum_le_sum
        intro p _
        omega
      _ = (∑ p ∈ primesLt P, (p - 2)) + ∑ _p ∈ primesLt P, 2 := Finset.sum_add_distrib
      _ = (∑ p ∈ primesLt P, (p - 2)) + 2 * (primesLt P).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Elementary Chebyshev lower bound: for all `P ≥ 200`,
`(primesLt P).card ≥ P / (4 * Real.log P)`. -/
lemma primesLt_card_lower {P : ℕ} (hP : 200 ≤ P) :
    (P : ℝ) / (4 * Real.log (P : ℝ)) ≤ ((primesLt P).card : ℝ) := by
  set m : ℕ := (P - 1) / 2
  have hm1 : 1 ≤ m := by omega
  have hsub : primesLt (2 * m + 1) ⊆ primesLt P := by
    intro p hp
    simp only [primesLt, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hcard_le : (primesLt (2 * m + 1)).card ≤ (primesLt P).card := Finset.card_le_card hsub
  have h4 : (4 : ℝ) ^ m ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) ^ (primesLt P).card := by
    have hnat : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (primesLt P).card := by
      calc
        4 ^ m ≤ (2 * m + 1) * m.centralBinom := le_trans (Nat.four_pow_le_two_mul_self_mul_centralBinom m hm1) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ (2 * m + 1) * (2 * m) ^ (primesLt (2 * m + 1)).card :=
          Nat.mul_le_mul_left _ (centralBinom_le_pow_primesLt m hm1)
        _ ≤ (2 * m + 1) * (2 * m) ^ (primesLt P).card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hcard_le)
    exact_mod_cast hnat
  have hlog_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by norm_cast; omega)
  have hlog_2m_le : Real.log ((2 * m : ℕ) : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log (by positivity) (by norm_cast; omega)
  have hlog_2m1_le : Real.log ((2 * m + 1 : ℕ) : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log (by positivity) (by norm_cast; omega)
  have hlog_ineq : (m : ℝ) * Real.log 4 ≤
      Real.log (P : ℝ) + ((primesLt P).card : ℝ) * Real.log (P : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : ((primesLt P).card : ℝ) * Real.log ((2 * m : ℕ) : ℝ) ≤
        ((primesLt P).card : ℝ) * Real.log (P : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_2m_le (Nat.cast_nonneg _)
    linarith
  have hlog4_ge : (1 : ℝ) ≤ Real.log 4 := by
    have h4e : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith
  have hm_ge : (P : ℝ) / 2 - 1 ≤ (m : ℝ) := by
    have : P ≤ 2 * m + 2 := by omega
    have : (P : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hlogP_le : Real.log (P : ℝ) ≤ (P : ℝ) / 8 := by
    have hsub1 : Real.log ((P : ℝ) / 16) ≤ (P : ℝ) / 16 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog16 : Real.log 16 ≤ 4 := by
      have : (16 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have hsplit : Real.log (P : ℝ) = Real.log ((P : ℝ) / 16) + Real.log 16 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      ring_nf
    have hP_ge : (200 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    linarith
  rw [div_le_iff₀ (by positivity)]
  have hP_ge : (200 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hml : (m : ℝ) ≤ (m : ℝ) * Real.log 4 := le_mul_of_one_le_right (Nat.cast_nonneg m) hlog4_ge
  nlinarith

/-- Quantitative logarithmic lower bound on `F(x)` for all sufficiently large `x`:
`Real.log (F x) ≥ (x : ℝ) / (5000 * (Real.log x) ^ 2)`. -/
theorem log_F_lower_eventually :
    ∀ᶠ x : ℕ in atTop,
      (x : ℝ) / (5000 * (Real.log (x : ℝ)) ^ 2) ≤ Real.log (F x : ℝ) := by
  filter_upwards [eventually_ge_atTop 1000000] with x hx
  set s : ℕ := Nat.sqrt x
  have hs_ge : 1000 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  set n : ℕ := s / 3
  have hn_ge : 333 ≤ n := by omega
  obtain ⟨P, hP, hP_gt, hP_le⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hP5 : 5 ≤ P := by omega
  have hP200 : 200 ≤ P := by omega
  have hP_le_s : P ≤ s := by omega
  have hPx : P * (P + 3) ≤ x := by
    have hs2 : s * s ≤ x := Nat.sqrt_le x
    have hP3_le : P + 3 ≤ s := by omega
    exact le_trans (Nat.mul_le_mul hP_le_s hP3_le) hs2
  set N : ℕ := (primesLt P).card
  have hF_ge_pow : 2 ^ (N * (N - 1) / 2 - 2 * N) ≤ F x :=
    le_trans (prod_prime_fact_ge_two_pow P) (F_ge_prod_prime_fact hP hP5 hPx)
  have hlog_ge : ((N * (N - 1) / 2 - 2 * N : ℕ) : ℝ) * Real.log 2 ≤ Real.log (F x : ℝ) := by
    have hpow_real : (2 : ℝ) ^ (N * (N - 1) / 2 - 2 * N) ≤ (F x : ℝ) := by
      exact_mod_cast hF_ge_pow
    have h1 := Real.log_le_log (by positivity) hpow_real
    rwa [Real.log_pow] at h1
  have hN_lower : (P : ℝ) / (4 * Real.log (P : ℝ)) ≤ (N : ℝ) := primesLt_card_lower hP200
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by norm_cast; omega)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by norm_cast; omega)
  have hlogP_le_logx : Real.log (P : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) (by norm_cast; nlinarith)
  have hP_lower : (P : ℝ) ≥ Real.sqrt (x : ℝ) / 4 := by
    have hsqrt_le : Real.sqrt (x : ℝ) ≤ (s : ℝ) + 1 := by
      have h1 : x < (s + 1) * (s + 1) := Nat.lt_succ_sqrt x
      have h2 : (x : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
        have : (x : ℝ) < ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    have hP_ge_n : (n : ℝ) ≤ (P : ℝ) := by exact_mod_cast le_of_lt hP_gt
    have hn_ge_s : ((s : ℝ) - 2) / 3 ≤ (n : ℝ) := by
      have : s ≤ 3 * n + 2 := by omega
      have : (s : ℝ) ≤ 3 * (n : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hs_r : (1000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge
    linarith
  have hN_ge_10 : 10 ≤ N := by
    have hlogP_le : Real.log (P : ℝ) ≤ (P : ℝ) / 40 := by
      have hsub1 : Real.log ((P : ℝ) / 80) ≤ (P : ℝ) / 80 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hlog80 : Real.log 80 ≤ 5 := by
        have h80 : (80 : ℝ) ≤ Real.exp 5 := by
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (80 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27 5
            _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h80
      have hsplit : Real.log (P : ℝ) = Real.log ((P : ℝ) / 80) + Real.log 80 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]; ring_nf
      have hP333 : (333 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 333 ≤ P)
      linarith
    have h10 : (10 : ℝ) ≤ (P : ℝ) / (4 * Real.log (P : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : (10 : ℝ) ≤ (N : ℝ) := le_trans h10 hN_lower
    exact_mod_cast this
  have hexp_ge : (N : ℝ) ^ 2 / 4 ≤ ((N * (N - 1) / 2 - 2 * N : ℕ) : ℝ) := by
    have hnat : N * N ≤ 4 * (N * (N - 1) / 2 - 2 * N) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN_ge_10
      rw [hk]
      have hsub : 10 + k - 1 = 9 + k := by omega
      rw [hsub]
      set q := (10 + k) * (9 + k) / 2
      have heven : 2 ∣ (10 + k) * (9 + k) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(5 + t) * (9 + (t + t)), by ring⟩
        · exact ⟨(10 + (2 * t + 1)) * (5 + t), by ring⟩
      have hdiv : 2 * q = (10 + k) * (9 + k) := Nat.mul_div_cancel' heven
      have hle : 2 * (10 + k) ≤ q := by nlinarith
      have h4 : 4 * (q - 2 * (10 + k)) + 8 * (10 + k) = 4 * q := by omega
      nlinarith
    have hreal : (N : ℝ) * (N : ℝ) ≤ 4 * ((N * (N - 1) / 2 - 2 * N : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 := Real.log_two_gt_d9
    linarith
  have hN_ge_sqrt : Real.sqrt (x : ℝ) / (16 * Real.log (x : ℝ)) ≤ (N : ℝ) := by
    calc
      Real.sqrt (x : ℝ) / (16 * Real.log (x : ℝ))
          = (Real.sqrt (x : ℝ) / 4) / (4 * Real.log (x : ℝ)) := by ring
      _ ≤ (P : ℝ) / (4 * Real.log (x : ℝ)) :=
        div_le_div_of_nonneg_right hP_lower (by positivity)
      _ ≤ (P : ℝ) / (4 * Real.log (P : ℝ)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg P) (by positivity)
          (mul_le_mul_of_nonneg_left hlogP_le_logx (by norm_num))
      _ ≤ (N : ℝ) := hN_lower
  have hN2_ge : (x : ℝ) / (256 * (Real.log (x : ℝ)) ^ 2) ≤ (N : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hN_ge_sqrt 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg x)] at hsq
    have : (16 * Real.log (x : ℝ)) ^ 2 = 256 * (Real.log (x : ℝ)) ^ 2 := by ring
    rwa [this] at hsq
  calc
    (x : ℝ) / (5000 * (Real.log (x : ℝ)) ^ 2)
        ≤ ((x : ℝ) / (256 * (Real.log (x : ℝ)) ^ 2)) / 4 * (1 / 2) := by
      have : (x : ℝ) / (256 * (Real.log (x : ℝ)) ^ 2) / 4 * (1 / 2) =
          (x : ℝ) / (2048 * (Real.log (x : ℝ)) ^ 2) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    _ ≤ ((N : ℝ) ^ 2 / 4) * Real.log 2 := by
      exact mul_le_mul (div_le_div_of_nonneg_right hN2_ge (by norm_num))
        hlog2_ge (by norm_num) (by positivity)
    _ ≤ ((N * (N - 1) / 2 - 2 * N : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.log_pos (by norm_num)))
    _ ≤ Real.log (F x : ℝ) := hlog_ge

/-- **Main Asymptotic Resolution of JSP-000993 / Erdős Problem #1188**:
`lim_{x → ∞} log(log(F(x))) / log(x) = 1`, equivalently `F(x) = exp(x^(1 + o(1)))`. -/
theorem erdos_1188_tendsto_one :
    Tendsto (fun x : ℕ => Real.log (Real.log (F x : ℝ)) / Real.log (x : ℝ)) atTop (nhds 1) := by
  have hlog_atTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hloglog_div : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))
      atTop (nhds 0) :=
    hlog_div.comp hlog_atTop
  have hconst_div : Tendsto (fun x : ℕ => Real.log 5000 / Real.log (x : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hlower_lim : Tendsto
      (fun x : ℕ => 1 - (Real.log 5000 / Real.log (x : ℝ) +
        2 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))))
      atTop (nhds 1) := by
    have h0 : Tendsto
        (fun x : ℕ => 1 - (Real.log 5000 / Real.log (x : ℝ) +
          2 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))))
        atTop (nhds (1 - (0 + 2 * 0))) :=
      tendsto_const_nhds.sub (hconst_div.add (tendsto_const_nhds.mul hloglog_div))
    simpa using h0
  have hlogx1_div : Tendsto (fun x : ℕ => Real.log (Real.log ((x : ℝ) + 1)) / Real.log (x : ℝ))
      atTop (nhds 0) := by
    have hshift : Tendsto (fun x : ℕ => Real.log (Real.log ((x + 1 : ℕ) : ℝ)) / Real.log ((x + 1 : ℕ) : ℝ))
        atTop (nhds 0) :=
      hloglog_div.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun x : ℕ => Real.log ((x + 1 : ℕ) : ℝ) / Real.log (x : ℝ))
        atTop (nhds 1) := by
      have h1 : ∀ᶠ x : ℕ in atTop,
          1 ≤ Real.log ((x + 1 : ℕ) : ℝ) / Real.log (x : ℝ) ∧
          Real.log ((x + 1 : ℕ) : ℝ) / Real.log (x : ℝ) ≤ 1 + Real.log 2 / Real.log (x : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with x hx
        have hlp : 0 < Real.log (x : ℝ) := Real.log_pos (by norm_cast)
        constructor
        · rw [one_le_div hlp]
          exact Real.log_le_log (by positivity) (by norm_cast; omega)
        · rw [div_le_iff₀ hlp]
          have hle2 : ((x + 1 : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by norm_cast; omega
          have := Real.log_le_log (by positivity) hle2
          rw [Real.log_mul (by norm_num) (by positivity)] at this
          have hmul : (1 + Real.log 2 / Real.log (x : ℝ)) * Real.log (x : ℝ) =
              Real.log (x : ℝ) + Real.log 2 := by field_simp
          linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop))
        (h1.mono fun _ h => h.1)
        (h1.mono fun _ h => h.2)
    have hprod : Tendsto
        (fun x : ℕ => (Real.log (Real.log ((x + 1 : ℕ) : ℝ)) / Real.log ((x + 1 : ℕ) : ℝ)) *
          (Real.log ((x + 1 : ℕ) : ℝ) / Real.log (x : ℝ)))
        atTop (nhds (0 * 1)) := hshift.mul hratio
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hlp1 : Real.log ((x + 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by norm_cast; omega)).ne'
    push_cast at hlp1 ⊢
    field_simp
  have hupper_lim : Tendsto
      (fun x : ℕ => 1 + Real.log (Real.log ((x : ℝ) + 1)) / Real.log (x : ℝ))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hlogx1_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [log_F_lower_eventually, eventually_ge_atTop 1000000] with x hlow hx
    have hlp : 0 < Real.log (x : ℝ) := Real.log_pos (by norm_cast; omega)
    have hrhs_pos : 0 < (x : ℝ) / (5000 * (Real.log (x : ℝ)) ^ 2) := by positivity
    have hlog2 := Real.log_le_log hrhs_pos hlow
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog2
    have hdiv := div_le_div_of_nonneg_right hlog2 (le_of_lt hlp)
    have hrew : (Real.log (x : ℝ) - (Real.log 5000 + (2 : ℕ) * Real.log (Real.log (x : ℝ)))) /
        Real.log (x : ℝ) =
        1 - (Real.log 5000 / Real.log (x : ℝ) +
          2 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) := by
      push_cast; field_simp
    rwa [hrew] at hdiv
  · filter_upwards [log_F_lower_eventually, eventually_ge_atTop 1000000] with x hlow hx
    have hlp : 0 < Real.log (x : ℝ) := Real.log_pos (by norm_cast; omega)
    have hlogF_pos : 0 < Real.log (F x : ℝ) :=
      lt_of_lt_of_le (by positivity) hlow
    have hup : Real.log (F x : ℝ) ≤ (x : ℝ) * Real.log ((x : ℝ) + 1) := log_F_le x
    have hlog2 := Real.log_le_log hlogF_pos hup
    have hlp1 : 0 < Real.log ((x : ℝ) + 1) := Real.log_pos (by norm_cast; omega)
    rw [Real.log_mul (by positivity) hlp1.ne'] at hlog2
    have hdiv := div_le_div_of_nonneg_right hlog2 (le_of_lt hlp)
    have hrew : (Real.log (x : ℝ) + Real.log (Real.log ((x : ℝ) + 1))) / Real.log (x : ℝ) =
        1 + Real.log (Real.log ((x : ℝ) + 1)) / Real.log (x : ℝ) := by
      field_simp
    rwa [hrew] at hdiv

end JSP993
