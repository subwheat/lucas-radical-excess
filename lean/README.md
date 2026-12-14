# Verrous formels de l'atlas (Lean 4 + Mathlib)

Ce dossier contient les preuves vérifiées par machine. Un verrou formel ne remplace pas une fiche : il certifie un énoncé précis cité par une fiche.

## FA26 : le théorème 1/p (Lucas–Wieferich)

Fichier : `AtlasLean/LucasWieferich.lean`. Aucun `sorry`. Axiomes utilisés : `propext`, `Classical.choice`, `Quot.sound` (les trois axiomes standard de Lean).

Énoncé vérifié (`lucas_wieferich_count`). Soit p un premier impair, U_n(P, Q) la suite de Lucas (U_0 = 0, U_1 = 1, U_{n+2} = P·U_{n+1} − Q·U_n) et (P₀, Q₀) une classe modulo p avec Q₀ ≠ 0 et P₀² − 4Q₀ ≠ 0. Soit τ le rang d'apparition de p (le plus petit n > 0 avec U_n(P₀, Q₀) = 0 modulo p). Alors exactement p des p² couples (P, Q) modulo p² au-dessus de (P₀, Q₀) vérifient U_τ(P, Q) = 0 modulo p². La proportion vaut 1/p.

```lean
theorem lucas_wieferich_count (hp2 : p ≠ 2) (P₀ Q₀ : ZMod p) (hQ : Q₀ ≠ 0)
    (hD : P₀ ^ 2 - 4 * Q₀ ≠ 0) (τ : ℕ) (hτ : IsRank P₀ Q₀ τ) :
    Nat.card {x : ZMod (p ^ 2) × ZMod (p ^ 2) //
      red p x.1 = P₀ ∧ red p x.2 = Q₀ ∧ U x.1 x.2 τ = 0} = p
```

Généralisation modulo p^k, vérifiée aussi (`lucas_wieferich_count_pow`, avec k = j + 1). Sous les mêmes hypothèses, exactement p^j des p^(2j) couples (P, Q) modulo p^(j+1) au-dessus de (P₀, Q₀) vérifient U_τ(P, Q) = 0 modulo p^(j+1). La proportion vaut p^−j, c'est-à-dire p^−(k−1).

```lean
theorem lucas_wieferich_count_pow (hp2 : p ≠ 2) (P₀ Q₀ : ZMod p) (hQ : Q₀ ≠ 0)
    (hD : P₀ ^ 2 - 4 * Q₀ ≠ 0) (τ : ℕ) (hτ : IsRank P₀ Q₀ τ) :
    Nat.card {x : ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) //
      redk p j x.1 = P₀ ∧ redk p j x.2 = Q₀ ∧ U x.1 x.2 τ = 0} = p ^ j
```

Énoncés d'accompagnement, vérifiés aussi :

- `rank_exists` : le rang d'apparition existe dès que Q₀ ≠ 0.
- `not_dvd_rank` : p ne divise pas τ.
- `dU_ne_zero` : la dérivée de U_τ en P ne s'annule pas modulo p.
- `hensel_step` : pour chaque relèvement de Q₀, un unique relèvement de P₀ annule U_τ modulo p².
- `card_all_lifts` : il y a p² relèvements de (P₀, Q₀).
- `hensel_unique_root` : dans un anneau fini où les éléments de réduction non nulle sont réguliers, un unique relèvement de P₀ annule U_τ pour chaque relèvement de Q₀. L'unicité vient de Taylor, l'existence d'un comptage (une injection d'un ensemble fini dans lui-même est surjective).
- `card_all_lifts_pow` : il y a p^(2j) relèvements de (P₀, Q₀) modulo p^(j+1).
- `dvd_U_iff` : pont avec les entiers, N | U_n(P, Q) dans ℤ si et seulement si U_n = 0 dans ℤ/N.

Ce qui n'est pas formalisé : le corollaire E[r_p − 1] = 1/(p − 1) (somme de la série géométrique, énoncé p-adique), la formule de Sanna v_p(U_{nτ}) = r_p + v_p(n), les cas hors théorème (p | D, p = 2) et le reste de la fiche FA26 (moyenne de W, obstacle en √X).

Différence avec la preuve écrite (`notes/FA26_preuve_proportion_LW.md`) : la preuve Lean n'utilise que la dérivée en P, par l'identité D·∂U_n/∂P = 2n·U_{n+1} − (n+1)·P·U_n et l'identité de Cassini, au lieu du gradient évalué dans F_{p²}. Pour p ∤ τ, elle passe par l'anneau F_p[x]/(x² − P₀x + Q₀) et le Frobenius : D·U_{pm} = D^{(p+1)/2}·U_m^p.

Le résultat est connu : Riasat, arXiv 2611.20650, Th. 1.3 et Cor. 5.1.

## Papier Lucas, lemme des produits (lemme 5.7)

Fichiers de preuve : `AtlasLean/ProductLemma.lean` (l'argument), `AtlasLean/LucasRank.lean` (rang d'apparition), `AtlasLean/ProductLemmaFinal.lean` (à partir des entiers). Fichiers de contrôle, proposés par un relecteur externe de la PR 44 et tenus à part des preuves : `AtlasLean/Audit57.lean` (interface arithmétique), `AtlasLean/Paper57.lean` (énoncé dans les termes du papier), `Check57.lean` (axiomes), `.github/workflows/lean-proof.yml` (CI). Ajoutés ensuite par Claude : `AtlasLean/RealX57.lean` (X réel, forme du papier) et `CheckRealX57.lean` (ses axiomes).

**Ce que Lean certifie** (`Atlas.Paper57.uniform`), pour X entier : pour tous k, s ≥ 1 il existe M ≥ 1 tel que, pour tout entier X ≥ 2 et tout premier p avec X < p⁴,

N^(k·s) ≤ M · X^k · p^s,  où N = #{(P, Q) ∈ B_X : p ∤ 2QD, v_p(U_τ) ≥ 5(k+1)·4^k}.

M est choisi avant X et p. La racine (k·s)-ième donne N ≤ M^(1/(k·s)) · p^(1/k) · X^(1/s). L'ensemble est celui du papier (`paperSet`) : P ≥ 1, 1 < Q ≤ X, P² < 4Q, pgcd(P, Q) = 1, p ≠ 2, p ∤ Q, p ∤ D, τ = premier indice n > 0 avec p | U_n. Il est construit comme un filtre de la boîte 1 ≤ P ≤ 4X, 2 ≤ Q ≤ X, et `mem_paperSet` prouve que la boîte n'oublie aucune ligne. `first_unique` : le rang existe et il est unique. `val_iff` : v_p(U_τ) ≥ K ⇔ p^K | U_τ, car U_n ≠ 0 pour n ≥ 1.

**X réel et lecture de X^(o(1))** (`AtlasLean/RealX57.lean`, contrôlé par `CheckRealX57.lean`). `paperSetR X p K` est l'ensemble B_X du papier pour X réel (1 < Q ≤ X avec Q entier) et `mem_paperSetR` prouve qu'il contient exactement les lignes éligibles. `Atlas.RealX57.lemma_5_7` : pour tout k ≥ 1 et tout ε > 0, il existe C > 0 tel que, pour tout réel X ≥ 2 et tout premier p avec X < p⁴,

N ≤ C · p^(1/k) · X^ε,  où N = #{(P, Q) ∈ B_X : p ∤ 2QD, v_p(U_τ) ≥ 5(k+1)·4^k}.

C ne dépend que de k et ε. C'est l'énoncé « ≪_k p^(1/k) X^(o(1)) » du lemme 5.7, lu comme « pour tout ε > 0 ». La preuve prend s ≥ 1/ε dans `uniform`, applique la borne à ⌊X⌋ et prend la racine (k·s)-ième.

**Ce que Lean ne certifie pas** : la traduction de la notation ≪ et X^(o(1)) en l'énoncé ci-dessus (c'est une lecture, à vérifier par le lecteur). La constante C est explicite mais très mauvaise ; Lean borne le nombre de sous-corps quadratiques de ℚ(w) par 2^(2^k), le papier par 2^k − 1.

**Comment c'est contrôlé** : le workflow `lean-proof.yml` se déclenche sur les événements configurés des pull requests, les envois vers `main` et les lancements manuels. Il vérifie les empreintes des fichiers de contrôle, compile avec les versions figées, vérifie que les théorèmes ne dépendent que de `propext`, `Classical.choice`, `Quot.sound`, vérifie qu'un axiome ajouté exprès est refusé, puis rejoue les preuves compilées dans le noyau, dans un bac à sable (`lake check --json`). La coche verte du workflow « Construire et publier le site » ne dit rien sur Lean.

**Énoncé intermédiaire** (`Atlas.ProductLemmaFinal.lemma_5_7_rank`) : soit p premier impair, k, m ≥ 1, 2 ≤ X < p⁴, et T un ensemble fini quelconque de couples d'entiers (P, Q) tels que P² − 4Q < 0, pgcd(P, Q) = 1, 2 ≤ Q ≤ X, p ∤ Q·D, et p^K | U_τ avec K = 5(k+1)·4^k. Alors

|T|^(k·m) ≤ 2^(k·m) · (m^(m·2^m))^(2k) · (2^k·(k^k + k!))^m · (6·2^(2^k))^(m·k) · X^(k(k+1)) · (p+1)^m.

Aucun corps n'est donné en hypothèse : le fichier construit le corps de décomposition des X² − PX + Q, les racines entières, l'idéal au-dessus de p, et démontre les tailles |σα| = √Q ≤ √X et l'absence de place réelle. Le passage de r_p à p^K | U_{p−ε} est dans `LucasRank.lean` : formule d'addition et divisibilité U_a | U_b pour a | b, τ | n dès que U_n ≡ 0 mod p, et loi de Lucas U_{p−ε} ≡ 0 mod p avec ε donné par D^((p−1)/2) = ±1. Le lemme est appliqué séparément aux deux classes ε = ±1 ; d'où le facteur 2^(k·m).

Les briques, dans l'ordre de la preuve :

Le lemme 5.7 du papier Lucas (lemme « produits » de la note FA28) borne le nombre de lignes (P, Q) de hauteur ≤ X sur lesquelles p^K divise U_τ. Sa preuve a cinq étapes. Lean vérifie ici des briques abstraites, puis leur assemblage :

- `root_unique`, `ncard_roots_le` (étape « résidus ») : dans un anneau où tout élément de réduction non nulle est inversible, deux racines n-ièmes de l'unité de même réduction sont égales dès que n ≠ 0 dans le corps résiduel ; il y en a donc au plus n.
- `prime_dvd_absNorm`, `eq_zero_of_mem_pow_of_conj_le` (étape « séparation », première version) : dans l'anneau des entiers d'un corps de nombres F, si A ∈ 𝔓^K pour un idéal propre 𝔓 contenant p, si tous les conjugués complexes de A sont de module ≤ B et si B^[F:ℚ] < p^K, alors A = 0.
- `eq_zero_of_mem_of_degree_le` (séparation, version utilisée) : si les entiers rationnels de l'idéal J sont multiples de N, si A ∈ J est de degré ≤ d sur ℚ, de conjugués de module ≤ B (B ≥ 1) et si B^d < N, alors A = 0. Le degré de F n'intervient pas, seulement celui de A : c'est ce qu'il faut, car le compositum de toutes les lignes est de degré non borné.
- `size_ineq` : avec K = 5(k+1)·4^k et p^4 > X ≥ 2, on a (2·X^k)^(4^k) < p^K.
- `choose_le_of_fibers` (conclusion) : si les parties à k éléments prennent leurs valeurs dans V et si chaque valeur a au plus r antécédents, alors C(M, k) ≤ r·|V|.
- `isUnit_mk_pow_of_notMem`, `card_le_mul_of_pow_congr` : hors d'un idéal maximal 𝔓 on est inversible modulo 𝔓^K ; une famille de fractions a/b avec a^n ≡ b^n mod 𝔓^K, séparées, chacune répétée au plus r fois, a au plus r·n éléments.
- `choose_le_of_lines` (**squelette du lemme 5.7**) : pour M lignes de racines α_i, β_i ∈ 𝓞 F, si β_i ∉ 𝔓, α_i^n ≡ β_i^n mod 𝔓^K, les entiers rationnels de 𝔓^K sont multiples de N, les conjugués sont de module ≤ c, les différences croisées de produits de k facteurs sont de degré ≤ d, (2c^(2k))^d < N, et chaque produit a au plus r représentations, alors C(M, k) ≤ r·n.
- `exists_choice_card_ge` (étape « choix des places ») : lemme de moyenne, un choix garde au moins la moyenne des lignes.
- `inverted_set_empty` (étape « comptage ») : lemme des signes, si toutes les valuations des facteurs sont ≥ 0 et chacun en a une > 0, inverser une partie non vide des facteurs change le produit.

- `finrank_sup_le_two_pow`, `natDegree_minpoly_le_of_mem`, `choose_le_of_quadratic_lines` : si chaque ligne a ses racines dans un sous-corps de degré ≤ 2, les différences croisées de produits de k facteurs sont de degré ≤ 4^k ; l'hypothèse de degré du squelette est donc démontrée.
- `pow_sub_pow_mem_of_dvd_U`, `choose_le_of_lucas_lines` (**squelette sur des lignes de Lucas**) : si p^K divise U_n(P_i, Q_i), alors α_i^n ≡ β_i^n mod 𝔓^K ; l'hypothèse de congruence est donc démontrée à partir de la suite de Lucas du fichier `LucasWieferich.lean`.

- `pow_dvd_of_mem_pow` (non-ramification) : si p ∈ 𝔓 et p ∉ 𝔓², tout entier rationnel de 𝔓^K est multiple de p^K (par la valuation 𝔓-adique de Mathlib).
- `notMem_sq_of_not_dvd_discr` : si p ne divise pas le discriminant de F, alors p ∉ 𝔓² (par le théorème de Mathlib « p ∤ disc ⇔ p non ramifié »).
- `choose_le_of_lucas_lines_unramified`, `choose_le_of_lucas_lines_disc` : le squelette sur des lignes de Lucas, sous p ∉ 𝔓², puis sous p ∤ disc F.
- `exists_ramification_index`, `choose_le_of_lucas_lines_any` (**sans hypothèse de ramification**) : pour e = v_𝔓(p), on a p^K ∈ 𝔓^(eK) et tout entier de 𝔓^(eK) est multiple de p^K. En travaillant modulo 𝔓^(eK) au lieu de 𝔓^K, le squelette sur des lignes de Lucas ne suppose plus rien sur la ramification de p dans le compositum.
- `prod_Q_eq_of_prod_eq`, `card_same_prod_le` (borne r, premier maillon) : si aux places choisies v_ℓ(γ_i) = e_ℓ·v_ℓ(Q_i) avec e_ℓ > 0, deux parties de même produit ∏γ_i ont le même N = ∏Q_i ; le nombre de représentations est donc au plus le nombre de parties de même N.
- `le_six_of_totient_le_two`, `card_units_le_six`, `finite_units_of_imag_quadratic`, `ncard_generators_le_six` (borne r, deuxième maillon) : dans un corps de degré 2 sans place réelle, toute unité est une racine de l'unité (formule du produit + Kronecker), une racine primitive n-ième force φ(n) ≤ 2 donc n ≤ 6 ; il y a au plus 6 unités, et un idéal principal a au plus 6 générateurs.
- `not_both_mem`, `intValuation_eq_of_notMem`, `card_le_two_mul_card_not`, `card_piFinset_le_two_pow_mul` (borne r, troisième maillon : places) : si α + β = P, αβ = Q avec P, Q premiers entre eux, aucun premier ne contient α et β ; si β ∉ 𝔩 alors v_𝔩(α) = v_𝔩(Q) ; si une permutation des premiers au-dessus de ℓ envoie « α ∈ 𝔩 » sur « β ∈ 𝔩 » (automorphisme de Galois), au moins la moitié de ces premiers évitent β ; et une fraction au moins 2^(−ω(Q)) des choix de places garde la ligne.
- `exists_algEquiv_swap`, `card_primes_le_two_mul_avoid`, `card_primes_le_two_mul_avoid_of_lucas` (places, branchement Galois) : dans F galoisien, si α + β = P, αβ = Q et α ∉ ℚ, il existe σ ∈ Gal(F/ℚ) avec σ(α) = β ; son action sur les idéaux maximaux au-dessus de ℓ montre qu'au moins la moitié d'entre eux évitent β.
- `intValuation_natCast_eq_pow`, `factorization_eq_of_intValuation_eq`, `prod_Q_eq_of_cross_eq`, `exists_mem_choice_card_mul_ge`, `natCast_not_isUnit`, `exists_places_same_N` (places, assemblage) : pour F galoisien et des lignes de Lucas dont tous les facteurs premiers de Q sont dans Λ, il existe un choix d'un idéal maximal au-dessus de chaque ℓ ∈ Λ qui garde au moins |T|/2^|Λ| lignes ; sur ces lignes, (∏_S α)(∏_S′ β) = (∏_S′ α)(∏_S β) entraîne ∏_S |Q_i| = ∏_S′ |Q_i|.
- `card_same_N_le`, `card_cross_le` (comptage) : si au plus m lignes partagent une même valeur de |Q|, il y a au plus (m·d(N))^k parties de k lignes de produit N ; avec `exists_places_same_N`, l'hypothèse `hr` du squelette vaut avec r = (m·δ)^k dès que d(N) ≤ δ.
- `le_absNorm_of_mem`, `span_eq_prod_places`, `ncard_kept_alpha_le_six` (même Q, mêmes places ⇒ même idéal) : pour une ligne gardée avec |N(α)| = Q, l'idéal (α) vaut ∏_ℓ (ω ℓ)^(v_ℓ(Q)), donc ne dépend que de Q et des places ; dans un corps quadratique imaginaire, au plus 6 valeurs de α gardées pour un même Q.
- `norm_eq_of_quadratic`, `finite_generators`, `choose_le_of_lucas_lines_field`, `card_le_of_lucas_lines_field` (lemme complet, corps fixé) : dans un corps quadratique galoisien, N(α) = Q ; pour des lignes de Lucas d'un même corps quadratique imaginaire, le lemme des produits est démontré de bout en bout sous forme explicite : |T| ≤ 2^w·M′ avec max(M′ + 1 − k, 0)^k ≤ k!·(6δ)^k·n, où w majore le nombre de facteurs premiers de chaque Q et δ majore d(N). Le choix des places coûte 2^w (w facteurs premiers de la ligne), pas 2^|Λ|.
- `card_same_N_le_labels`, `card_cross_le_labels`, `card_kept_same_field_le_six`, `fix_alpha_of_fix_prod`, `adjoin_le_of_cross`, `finrank_adjoin_eq_two`, `choose_le_of_lucas_lines_general` (lemme pour des corps différents) : comptage par couple (corps, Q) ; restriction des places de L à un sous-corps quadratique, d'où au plus 6 lignes gardées par (corps, Q) ; un automorphisme qui fixe w = ∏ α/β fixe chaque α (valuations aux places choisies), donc les corps des lignes sont dans ℚ(w) ; assemblage : C(|T′|, k) ≤ (6ρδ)^k·n avec |T| ≤ 2^t·|T′|, où ρ majore le nombre de sous-corps quadratiques de ℚ(w).
- `exists_choice_card_mul_ge`, `pow_le_of_choose_le`, `card_bound_of_choices` (passage final) : pour k ≥ 1, si chaque ligne est gardée par au moins une fraction 2^(−w) des choix de places et si, pour chaque choix, les M′ lignes gardées vérifient C(M′, k) ≤ R, alors il existe un choix avec M ≤ 2^w·M′ et max(M′ + 1 − k, 0)^k ≤ k!·R. On en déduit M ≤ 2^w·(k − 1 + (k!·R)^(1/k)). La partie positive traduit la soustraction tronquée de Lean sur les entiers naturels.

- `ncard_subfields_le`, `finrank_adjoin_prod_le`, `choose_le_of_lucas_lines_closed` (borne ρ) : un corps de nombres M a au plus 2^[M:ℚ] sous-corps ; ℚ(w) est de degré ≤ 2^k, d'où ρ ≤ 2^(2^k) (plus faible que 2^k − 1, mais suffisant : c'est une constante en k).
- `succ_pow_le`, `card_divisors_pow_le`, `two_pow_card_primeFactors_le`, `card_pow_le_of_lucas_lines` (partie analytique) : d(N)^m ≤ m^(m·2^m)·N et 2^ω(Q) ≤ d(Q), d'où la forme |T|^(k m) ≤ C·X^(k(k+1))·n^m.
- `LucasRank.lean` : `U_add`, `U_dvd_U_mul`, `U_dvd_U_of_dvd`, `rank_dvd`, `U_p_sub_eps`, `pow_dvd_U_p_sub_eps` (de r_p ≥ K à p^K | U_{p−ε}).
- `ProductLemmaFinal.lean` : `isIntegral_of_root`, `not_rat_of_root`, `nrRealPlaces_eq_zero_of_root`, `normSq_of_root`, `norm_le_of_root`, `exists_root_in_splittingField`, `card_pow_le_of_roots`, `card_pow_le_of_integer_lines`, `lemma_5_7`, `lemma_5_7_rank` (branchement sur les entiers).

Le fichier importe aussi la théorie de la ramification et des discriminants de Mathlib : sans cache, environ 7 300 modules.

## Vérifier

```
cd lean
lake exe cache get        # récupère Mathlib compilé
lake build
lake env lean Check57.lean   # axiomes des théorèmes finaux
lake env lean CheckRealX57.lean   # axiomes de l'énoncé pour X réel
lake check --json            # relecture par le noyau (Linux, bubblewrap)
```

Versions : Lean `v4.37.0-rc2`, Mathlib au commit `f1d23bf8` (12 déc. 2026), fixés dans `lean-toolchain` et `lake-manifest.json`.
