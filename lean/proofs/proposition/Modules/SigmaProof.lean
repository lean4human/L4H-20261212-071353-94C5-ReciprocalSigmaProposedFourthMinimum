import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace ReciprocalSigma

def recip : ArithmeticFunction ℚ := ⟨fun n => 1 / (ArithmeticFunction.sigma 1 n : ℚ), by simp⟩

theorem recip_mult : recip.IsMultiplicative := by
  constructor
  · simp [recip]
  · intro m n h
    change 1 / (ArithmeticFunction.sigma 1 (m * n) : ℚ) =
      1 / (ArithmeticFunction.sigma 1 m : ℚ) * (1 / (ArithmeticFunction.sigma 1 n : ℚ))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
    rw [one_div_mul_one_div]

def sigmaSum (n : ℕ) : ℚ :=
  n.divisors.sum (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))

theorem sigmaSum_is_mult :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul recip_mult

theorem zeta_recip_apply (n : ℕ) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip) n =
      sigmaSum n :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem sigmaSum_mul {m n : ℕ} (h : m.Coprime n) :
    sigmaSum (m * n) = sigmaSum m * sigmaSum n := by
  simpa only [zeta_recip_apply] using sigmaSum_is_mult.map_mul_of_coprime h

def geom (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), p ^ i

def localTotal (p k : ℕ) : ℚ := ∑ i ∈ Finset.range (k + 1), 1 / (geom p i : ℚ)

theorem sigmaSum_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigmaSum (p ^ k) = localTotal p k := by
  unfold sigmaSum localTotal
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [geom, ArithmeticFunction.sigma_one_apply_prime_pow hp]

theorem geom_pos (p k : ℕ) : 0 < geom p k := by
  unfold geom
  have h : p ^ (0 : ℕ) ≤ ∑ i ∈ Finset.range (k + 1), p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))
  simp only [pow_zero] at h
  omega

theorem localTotal_nonneg (p k : ℕ) : 0 ≤ localTotal p k := by
  unfold localTotal
  positivity

theorem localTotal_prime_order {p q k : ℕ} (hpq : p ≤ q) :
    localTotal q k ≤ localTotal p k := by
  apply Finset.sum_le_sum
  intro i hi
  have hle : geom p i ≤ geom q i := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.pow_le_pow_left hpq _
  exact one_div_le_one_div_of_le (by exact_mod_cast geom_pos p i) (by exact_mod_cast hle)

theorem sigmaSum_factored {n : ℕ} (hn : n ≠ 0) :
    sigmaSum n = ∏ p ∈ n.primeFactors, localTotal p (n.factorization p) := by
  rw [← zeta_recip_apply, sigmaSum_is_mult.multiplicative_factorization _ hn]
  apply Finset.prod_congr rfl
  intro p hp
  change (_ : ArithmeticFunction ℚ) _ = _
  rw [zeta_recip_apply, sigmaSum_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end ReciprocalSigma

namespace ReciprocalSigma

theorem sigmaSum_nonneg (n : ℕ) : 0 ≤ sigmaSum n := by
  unfold sigmaSum
  positivity

theorem replace_missing_prime {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpn : ¬ p ∣ n) (hqn : q ∣ n) :
    ∃ m, 0 < m ∧ m < n ∧ sigmaSum n ≤ sigmaSum m := by
  let e := n.factorization q
  have he : 0 < e := hq.factorization_pos_of_dvd hn.ne' hqn
  have hpow : q ^ e ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  obtain ⟨a, hna⟩ := hpow
  have ha : 0 < a := by
    by_contra! ha
    simp [Nat.eq_zero_of_le_zero ha] at hna
    omega
  have hqa : ¬ q ∣ a := by
    rintro ⟨b, hb⟩
    have h : q ^ (e + 1) ∣ n := ⟨b, by rw [hna, hb, pow_succ, mul_assoc]⟩
    have hbad : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization hn.ne').mp h
    omega
  have hpa : ¬ p ∣ a := by
    intro h
    exact hpn (h.trans ⟨q ^ e, by simpa [Nat.mul_comm] using hna⟩)
  have hcp := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
  have hcq := (hq.coprime_iff_not_dvd.mpr hqa).pow_left e
  refine ⟨p ^ e * a, Nat.mul_pos (Nat.pow_pos hp.pos) ha, ?_, ?_⟩
  · rw [hna]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hpq he.ne') ha
  · rw [hna, sigmaSum_mul hcq, sigmaSum_mul hcp, sigmaSum_prime_pow hp, sigmaSum_prime_pow hq]
    exact mul_le_mul_of_nonneg_right (localTotal_prime_order hpq.le) (sigmaSum_nonneg a)

theorem least_prime_support_initial {n : ℕ} (hn : 0 < n) {c : ℚ}
    (h : c ≤ sigmaSum n) (least : ∀ m, 0 < m → m < n → sigmaSum m < c) :
    ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → q ∣ n → p ∣ n := by
  intro p q hp hq hpq hqn
  by_contra hpn
  obtain ⟨m, hm, hmn, hval⟩ := replace_missing_prime hn hp hq hpq hpn hqn
  exact (not_lt_of_ge (h.trans hval)) (least m hm hmn)

end ReciprocalSigma

namespace ReciprocalSigma

def fourthCandidate : ℕ := 4658179125600

theorem fourthCandidate_exact : sigmaSum fourthCandidate = 2892231281 / 719953920 := by
  rw [show fourthCandidate = ((2 : ℕ) ^ 5 * ((3 : ℕ) ^ 3 * ((5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))))))) from rfl]
  rw [sigmaSum_mul (m := (2 : ℕ) ^ 5) (n := (3 : ℕ) ^ 3 * ((5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 2) (k := 5) (by decide)]
  rw [sigmaSum_mul (m := (3 : ℕ) ^ 3) (n := (5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 3) (k := 3) (by decide)]
  rw [sigmaSum_mul (m := (5 : ℕ) ^ 2) (n := (7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 5) (k := 2) (by decide)]
  rw [sigmaSum_mul (m := (7 : ℕ) ^ 1) (n := (11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 7) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (11 : ℕ) ^ 1) (n := (13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 11) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (13 : ℕ) ^ 1) (n := (17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))) (by decide)]
  rw [sigmaSum_prime_pow (p := 13) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (17 : ℕ) ^ 1) (n := (19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))) (by decide)]
  rw [sigmaSum_prime_pow (p := 17) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (19 : ℕ) ^ 1) (n := (23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)) (by decide)]
  rw [sigmaSum_prime_pow (p := 19) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (23 : ℕ) ^ 1) (n := (29 : ℕ) ^ 1) (by decide)]
  rw [sigmaSum_prime_pow (p := 23) (k := 1) (by decide)]
  rw [sigmaSum_prime_pow (p := 29) (k := 1) (by decide)]
  decide +kernel

theorem fourthCandidate_mem : 0 < fourthCandidate ∧ Int.floor (sigmaSum fourthCandidate) = 4 := by
  refine ⟨by decide, ?_⟩
  rw [fourthCandidate_exact]
  apply Int.floor_eq_iff.mpr
  norm_num

end ReciprocalSigma

open scoped BigOperators

namespace ReciprocalSigma

def term (p e : ℕ) : ℚ := 1 / (geom p e : ℚ)

theorem term_pos (p e : ℕ) : 0 < term p e := by
  exact one_div_pos.mpr (by exact_mod_cast geom_pos p e)

theorem geom_mono (p : ℕ) : Monotone (geom p) := by
  apply monotone_nat_of_le_succ
  intro e
  simp [geom, Finset.sum_range_succ]

theorem term_anti (p : ℕ) : Antitone (term p) := by
  intro e f hef
  exact one_div_le_one_div_of_le
    (by exact_mod_cast geom_pos p e)
    (by exact_mod_cast geom_mono p hef)

theorem localTotal_succ (p e : ℕ) :
    localTotal p (e + 1) = localTotal p e + term p (e + 1) := by
  simp [localTotal, term, Finset.sum_range_succ]

theorem localTotal_mono (p : ℕ) : Monotone (localTotal p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [localTotal_succ]
  linarith [term_pos p (e + 1)]

theorem localTotal_pos (p e : ℕ) : 0 < localTotal p e := by
  refine lt_of_lt_of_le ?_ (localTotal_mono p (Nat.zero_le e))
  simp [localTotal, geom]

theorem localTotal_ratio (p e : ℕ) :
    localTotal p (e + 1) / localTotal p e = 1 + term p (e + 1) / localTotal p e := by
  conv_lhs => rw [localTotal_succ, add_div, div_self (localTotal_pos p e).ne']

theorem localTotal_ratio_anti (p : ℕ) :
    Antitone (fun e => localTotal p (e + 1) / localTotal p e) := by
  apply antitone_nat_of_succ_le
  intro e
  rw [localTotal_ratio p (e + 1), localTotal_ratio p e]
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right
    (term_anti p (Nat.le_succ (e + 1))) (localTotal_pos p (e + 1)).le).trans
    (div_le_div_of_nonneg_left (term_pos p (e + 1)).le
      (localTotal_pos p e) (localTotal_mono p (Nat.le_succ e)))

def gain (d p e : ℕ) : ℚ := (localTotal p (e + 1) / localTotal p e) ^ d / p

theorem gain_pos (d p e : ℕ) (hp : 0 < p) : 0 < gain d p e := by
  unfold gain
  exact div_pos (pow_pos (div_pos (localTotal_pos p _) (localTotal_pos p _)) _)
    (by exact_mod_cast hp)

theorem gain_anti (d p : ℕ) (hp : 0 < p) : Antitone (gain d p) := by
  intro e f hef
  unfold gain
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (localTotal_pos p _).le (localTotal_pos p _).le)
      (localTotal_ratio_anti p hef) _)
    (by exact_mod_cast hp.le)

theorem localTotal_zero (p : ℕ) : localTotal p 0 = 1 := by
  simp [localTotal, geom]

theorem gain_first (d p : ℕ) : gain d p 0 = (1 + 1 / ((p : ℚ) + 1)) ^ d / p := by
  rw [gain, localTotal_ratio, localTotal_zero, div_one]
  have h : geom p 1 = p + 1 := by
    norm_num [geom, Finset.sum_range_succ, Nat.add_comm]
  simp [term, h]

theorem gain_first_anti (d : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    gain d q 0 ≤ gain d p 0 := by
  rw [gain_first, gain_first]
  have hpq' : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h : 1 + 1 / ((q : ℚ) + 1) ≤ 1 + 1 / ((p : ℚ) + 1) := by
    gcongr
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (hp'.le.trans hpq')).trans
    (div_le_div_of_nonneg_left (by positivity) hp' hpq')

def score (d p e : ℕ) : ℚ := localTotal p e ^ d / (p : ℚ) ^ e

theorem score_pos (d p e : ℕ) (hp : 0 < p) : 0 < score d p e := by
  unfold score
  exact div_pos (pow_pos (localTotal_pos p e) _) (pow_pos (by exact_mod_cast hp) _)

theorem score_succ (d p e : ℕ) (hp : 0 < p) :
    score d p (e + 1) = score d p e * gain d p e := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  unfold score gain
  rw [div_pow, pow_succ (p : ℚ) e]
  field_simp [hp'.ne', (localTotal_pos p e).ne']

theorem score_le_of_gain_le (d p E : ℕ) (hp : 0 < p) (hg : gain d p E ≤ 1)
    {a b : ℕ} (hEa : E ≤ a) (hab : a ≤ b) : score d p b ≤ score d p a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hgb := (gain_anti d p hp (hEa.trans hab)).trans hg
    rw [score_succ d p b hp]
    exact (mul_le_of_le_one_right (score_pos d p b hp).le hgb).trans ih

theorem score_le_of_one_le_gain (d p E : ℕ) (hp : 0 < p)
    (hg : ∀ e < E, 1 ≤ gain d p e) {a b : ℕ} (hab : a ≤ b) (hE : b ≤ E) :
    score d p a ≤ score d p b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [score_succ d p b hp]
    exact (ih (b.le_succ.trans hE)).trans
      (le_mul_of_one_le_right (score_pos d p b hp).le (hg b (by omega)))

theorem score_le_best (d p E e : ℕ) (hp : 0 < p)
    (hbelow : ∀ i < E, 1 ≤ gain d p i) (habove : gain d p E ≤ 1) :
    score d p e ≤ score d p E := by
  rcases le_total e E with he | he
  · exact score_le_of_one_le_gain d p E hp hbelow he le_rfl
  · exact score_le_of_gain_le d p E hp habove le_rfl he

end ReciprocalSigma

open scoped BigOperators

namespace ReciprocalSigma

theorem support_measure {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem score_zero (d p : ℕ) : score d p 0 = 1 := by
  simp [score, localTotal_zero]

theorem score_product (d : ℕ) {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, score d p (n.factorization p) = sigmaSum n ^ d / n := by
  rw [← Finset.prod_subset hs (f := fun p => score d p (n.factorization p))]
  · simp only [score, Finset.prod_div_distrib, Finset.prod_pow]
    rw [← sigmaSum_factored hn]
    congr 1
    exact_mod_cast support_measure hn
  · intro p hp hnot
    have he : n.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
    rw [he, score_zero]

theorem ratio_product (d : ℕ) {N n : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (s : Finset ℕ)
    (hsN : N.primeFactors ⊆ s) (hsn : n.primeFactors ⊆ s) :
    ∏ p ∈ s, score d p (N.factorization p) / score d p (n.factorization p) =
      (sigmaSum N / sigmaSum n) ^ d * ((n : ℚ) / N) := by
  rw [Finset.prod_div_distrib, score_product d hN s hsN, score_product d hn s hsn]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem local_loss_lt {s : Finset ℕ} {f : ℕ → ℚ} {p : ℕ} (hp : p ∈ s)
    (hf : ∀ q ∈ s, 1 ≤ f q) {b : ℚ} (hb : (∏ q ∈ s, f q) < b) :
    f p < b := by
  have hp' := hf p hp
  have hh : 1 ≤ ∏ q ∈ s.erase p, f q :=
    Finset.one_le_prod₀ (fun q hq => hf q (Finset.mem_of_mem_erase hq))
  rw [← Finset.mul_prod_erase s f hp] at hb
  exact (le_mul_of_one_le_right (zero_le_one.trans hp') hh).trans_lt hb

theorem mass_product {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hs (f := fun p => p ^ n.factorization p), support_measure hn]
  intro p hp hnot
  have he : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
  rw [he, pow_zero]

theorem total_product {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, localTotal p (n.factorization p) = sigmaSum n := by
  rw [← Finset.prod_subset hs (f := fun p => localTotal p (n.factorization p)),
    ← sigmaSum_factored hn]
  intro p hp hnot
  have he : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
  rw [he, localTotal_zero]

theorem factorization_power_product {s : Finset ℕ} {E : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) {p : ℕ} (hp : p ∈ s) :
    (∏ q ∈ s, q ^ E q).factorization p = E p := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self (hs p hp)
  · intro q hq hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hdvd := (hs p hp).dvd_of_dvd_pow h
    exact hne ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs q hq)).mp hdvd).symm

theorem primeFactors_power_product {s : Finset ℕ} {E : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) : (∏ q ∈ s, q ^ E q).primeFactors ⊆ s := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpd
  have h := hpp.dvd_of_dvd_pow hpq
  exact (Nat.prime_dvd_prime_iff_eq hpp (hs q hq)).mp h ▸ hq

theorem factorization_eq_zero_outside {n : ℕ} {s : Finset ℕ}
    (hs : n.primeFactors ⊆ s) {p : ℕ} (hp : p ∉ s) : n.factorization p = 0 := by
  have hnot : p ∉ n.primeFactors := fun h => hp (hs h)
  simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot

def vectors (choices : ℕ → List ℕ) : List ℕ → List (ℕ × ℚ)
  | [] => [(1, 1)]
  | p :: ps => (choices p).flatMap fun e =>
      (vectors choices ps).map fun (n, g) => (p ^ e * n, localTotal p e * g)

theorem vectors_cover (choices : ℕ → List ℕ) (ps : List ℕ) (E : ℕ → ℕ)
    (h : ∀ p ∈ ps, E p ∈ choices p) :
    ((ps.map fun p => p ^ E p).prod, (ps.map fun p => localTotal p (E p)).prod)
      ∈ vectors choices ps := by
  induction ps with
  | nil => simp [vectors]
  | cons p ps ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨E p, h p (by simp), List.mem_map.mpr ?_⟩
    exact ⟨_, ih (fun q hq => h q (by simp [hq])), rfl⟩

def fourthPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def fourthExponent (p : ℕ) : ℕ :=
  if p = 2 then 5 else if p = 3 then 3 else if p = 5 then 2 else if p ≤ 29 then 1 else 0

def fourthChoices (p : ℕ) : List ℕ :=
  if p = 2 then [4, 5, 6] else if p = 3 then [3, 4] else if p = 7 then [1, 2]
  else if p = 29 ∨ p = 31 then [0, 1] else [fourthExponent p]

theorem fourthPrimes_nodup : fourthPrimes.Nodup := by decide +kernel

theorem fourthPrimes_prime (p : ℕ) (hp : p ∈ fourthPrimes.toFinset) : p.Prime := by
  have hall : ∀ p ∈ fourthPrimes.toFinset, p.Prime := by decide +kernel
  exact hall p hp

theorem prime_small_four {p : ℕ} (hp : p.Prime) (hb : p < 37) :
    p ∈ fourthPrimes.toFinset := by
  have h : ∀ i : Fin 37, i.val.Prime → i.val ∈ fourthPrimes.toFinset := by decide +kernel
  exact h ⟨p, hb⟩ hp

theorem fourthCandidate_product :
    fourthCandidate = ∏ p ∈ fourthPrimes.toFinset, p ^ fourthExponent p := by
  rw [List.prod_toFinset _ fourthPrimes_nodup]
  decide +kernel

theorem fourthCandidate_support : fourthCandidate.primeFactors ⊆ fourthPrimes.toFinset := by
  rw [fourthCandidate_product]
  exact primeFactors_power_product fourthPrimes_prime

theorem fourthCandidate_factorization {p : ℕ} (hp : p ∈ fourthPrimes.toFinset) :
    fourthCandidate.factorization p = fourthExponent p := by
  rw [fourthCandidate_product]
  exact factorization_power_product fourthPrimes_prime hp

def fourthLocalEvidence (p : ℕ) : Prop :=
  let E := fourthExponent p
  (E = 0 ∨ 1 ≤ gain 107 p (E - 1)) ∧ gain 107 p E ≤ 1 ∧
    (8 / 5 : ℚ) * score 107 p (E + 2) ≤ score 107 p E ∧
    ∀ e : Fin (E + 2), score 107 p E < (8 / 5 : ℚ) * score 107 p e.val →
      e.val ∈ fourthChoices p

theorem fourthLocalEvidence_checked {p : ℕ} (hp : p ∈ fourthPrimes.toFinset) :
    fourthLocalEvidence p := by
  simp only [List.mem_toFinset, fourthPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold fourthLocalEvidence
  all_goals decide +kernel

theorem fourth_large_prime_gain : (8 / 5 : ℚ) * gain 107 37 0 ≤ 1 := by
  rw [gain_first]
  decide +kernel

theorem fourth_global_margin : (sigmaSum fourthCandidate / 4) ^ (107 : ℕ) < (8 / 5 : ℚ) := by
  rw [fourthCandidate_exact]
  decide +kernel

theorem fourth_vector_check :
    (vectors fourthChoices fourthPrimes).all
      (fun v => decide (v.1 < fourthCandidate → v.2 < 4)) = true := by
  decide +kernel


theorem fourth_large_prime_score {p e : ℕ} (hp : 37 ≤ p) (he : 0 < e) :
    score 107 p e ≤ 1 / (8 / 5 : ℚ) := by
  have hp0 : 0 < p := by omega
  have hh : gain 107 p 0 ≤ 1 / (8 / 5 : ℚ) := by
    apply (gain_first_anti 107 (by decide : 0 < 37) hp).trans
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 8 / 5)).mpr
    rw [mul_comm]
    exact fourth_large_prime_gain
  have hle : gain 107 p 0 ≤ 1 := hh.trans (by norm_num)
  apply (score_le_of_gain_le 107 p 0 hp0 hle (a := 1) (by omega) he).trans
  simpa [score_zero] using (score_succ 107 p 0 hp0).le.trans (by simpa [score_zero] using hh)

theorem fourth_local_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    score 107 p e ≤ score 107 p (fourthCandidate.factorization p) := by
  by_cases hmem : p ∈ fourthPrimes.toFinset
  · rw [fourthCandidate_factorization hmem]
    obtain ⟨hlo, hhi, _, _⟩ := fourthLocalEvidence_checked hmem
    apply score_le_best 107 p _ e hp.pos _ hhi
    intro i hi
    rcases hlo with h | h
    · omega
    · exact h.trans (gain_anti 107 p hp.pos (show i ≤ fourthExponent p - 1 by omega))
  · rw [factorization_eq_zero_outside fourthCandidate_support hmem, score_zero]
    by_cases he : e = 0
    · simp [he, score_zero]
    · have h37 : 37 ≤ p := by
        by_contra! h
        exact hmem (prime_small_four hp h)
      exact (fourth_large_prime_score h37 (Nat.pos_of_ne_zero he)).trans (by norm_num)

theorem fourth_compact_below {n : ℕ} (hn : 0 < n) (hb : n < fourthCandidate) :
    sigmaSum n < 4 := by
  by_contra! hval
  let s := fourthCandidate.primeFactors ∪ n.primeFactors
  let loss (p : ℕ) := score 107 p (fourthCandidate.factorization p) /
    score 107 p (n.factorization p)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hlo (p : ℕ) (hp : p ∈ s) : 1 ≤ loss p :=
    (one_le_div (score_pos 107 p _ (hprime p hp).pos)).2
      (fourth_local_bound (hprime p hp) _)
  have hglobal : (∏ p ∈ s, loss p) < (8 / 5 : ℚ) := by
    unfold loss
    rw [ratio_product 107 fourthCandidate_mem.1.ne' hn.ne' s
      Finset.subset_union_left Finset.subset_union_right]
    have hratio : (n : ℚ) / fourthCandidate ≤ 1 :=
      (div_le_one (by exact_mod_cast fourthCandidate_mem.1)).mpr (by exact_mod_cast hb.le)
    have hg := sigmaSum_nonneg fourthCandidate
    apply lt_of_le_of_lt ?_ fourth_global_margin
    exact (mul_le_of_le_one_right (by positivity) hratio).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hg (by norm_num) hval) _)
  have hlocal (p : ℕ) (hp : p ∈ s) :
      score 107 p (fourthCandidate.factorization p) <
        (8 / 5 : ℚ) * score 107 p (n.factorization p) :=
    (div_lt_iff₀ (score_pos 107 p _ (hprime p hp).pos)).mp
      (local_loss_lt hp hlo hglobal)
  have hnSub : n.primeFactors ⊆ fourthPrimes.toFinset := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hnot
    have h37 : 37 ≤ p := by
      by_contra! h
      exact hnot (prime_small_four hpp h)
    have he : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hh := hlocal p (Finset.mem_union_right _ hp)
    rw [factorization_eq_zero_outside fourthCandidate_support hnot, score_zero] at hh
    have hle := mul_le_mul_of_nonneg_left (fourth_large_prime_score h37 he)
      (by norm_num : (0 : ℚ) ≤ 8 / 5)
    norm_num at hle
    exact (not_lt_of_ge hle) hh
  have hchoices (p : ℕ) (hp : p ∈ fourthPrimes) : n.factorization p ∈ fourthChoices p := by
    have hp' := List.mem_toFinset.mpr hp
    have hpp := fourthPrimes_prime p hp'
    have hh : score 107 p (fourthExponent p) <
        (8 / 5 : ℚ) * score 107 p (n.factorization p) := by
      by_cases hs : p ∈ s
      · simpa only [fourthCandidate_factorization hp'] using hlocal p hs
      · have hN : fourthCandidate.factorization p = 0 :=
          factorization_eq_zero_outside Finset.subset_union_left hs
        have hn' : n.factorization p = 0 :=
          factorization_eq_zero_outside Finset.subset_union_right hs
        rw [← fourthCandidate_factorization hp', hN, hn', score_zero]
        norm_num
    obtain ⟨_, hhi, hcut, hcheck⟩ := fourthLocalEvidence_checked hp'
    have hel : n.factorization p < fourthExponent p + 2 := by
      by_contra! hh'
      have hmono := score_le_of_gain_le 107 p (fourthExponent p) hpp.pos hhi
        (a := fourthExponent p + 2) (by omega) hh'
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hcut)) hh
    exact hcheck ⟨n.factorization p, hel⟩ hh
  have hvector := vectors_cover fourthChoices fourthPrimes n.factorization hchoices
  rw [← List.prod_toFinset _ fourthPrimes_nodup, ← List.prod_toFinset _ fourthPrimes_nodup,
    mass_product hn.ne' hnSub, total_product hn.ne' hnSub] at hvector
  have hf := List.all_eq_true.mp fourth_vector_check _ hvector
  exact (not_lt_of_ge hval) ((decide_eq_true_eq.mp hf) hb)

theorem fourth_is_least :
    IsLeast {k : ℕ | 0 < k ∧ Int.floor (sigmaSum k) = (4 : ℤ)} fourthCandidate := by
  refine ⟨fourthCandidate_mem, ?_⟩
  intro n h
  obtain ⟨hn, hfloor⟩ := h
  by_contra! hb
  have hge := (Int.floor_eq_iff.mp hfloor).1
  norm_num at hge
  exact (fourth_compact_below hn hb).not_ge hge

end ReciprocalSigma
