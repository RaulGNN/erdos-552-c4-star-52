/*
 * rupcheck2.c -- streaming forward RUP checker with deletions (no code shared with sat2.c).
 * Usage: rupcheck2 in.cnf proof|- "cube literals"
 * Checks that  F & cube  is refuted: each lemma must follow by reverse unit propagation from
 * F, the cube units and the earlier (undeleted) lemmas.  Deletions only remove clauses from the
 * active set; units already on the persistent trail are kept (they are consequences of F & cube),
 * so every accepted lemma is a logical consequence.  Prints VERIFIED iff the empty clause is
 * derived by the checker itself.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef struct { int id, blk; } Watch;
typedef struct { Watch *a; int n, m; } List;
typedef struct { long off; int len; int next; uint64_t key; } Cls;   /* off<0: deleted */
static int nvar; static int8_t *asg_, *asg; static List *wl_, *wl; static int *stk, top, head;
static int *pool; static long pn, pm, dead; static Cls *cs; static int cn, cm; static int *tab; static int tabm;
static int refuted = 0; static long lemmas = 0, dels = 0, miss = 0;
static uint64_t mix(int l) { uint64_t z = (uint64_t)(int64_t)l * 0x9E3779B97F4A7C15ULL; z ^= z >> 29; z *= 0xBF58476D1CE4E5B9ULL; return z ^ (z >> 32); }
static uint64_t keyof(const int *l, int n) { uint64_t s = 0, x = 0; for (int i = 0; i < n; i++) { uint64_t h = mix(l[i]); s += h; x ^= h * 31; } return s ^ (x << 1) ^ n; }
static void watch(int lit, int id, int blk) { List *w = &wl[lit]; if (w->n == w->m) { w->m = w->m ? 2 * w->m : 4; w->a = realloc(w->a, w->m * sizeof(Watch)); } w->a[w->n].id = id; w->a[w->n++].blk = blk; }
static void put(int l) { asg[l] = 1; asg[-l] = -1; stk[top++] = l; }
static void back(int t) { while (top > t) { int l = stk[--top]; asg[l] = asg[-l] = 0; } head = top; }
static int propagate(void) {                           /* 1 = conflict */
    while (head < top) {
        int f = -stk[head++]; List *w = &wl[f]; int i = 0, j = 0, n = w->n;
        while (i < n) {
            Watch x = w->a[i++];
            if (asg[x.blk] > 0) { w->a[j++] = x; continue; }
            if (cs[x.id].off < 0) continue;
            int *c = pool + cs[x.id].off, len = cs[x.id].len;
            if (c[0] == f) { c[0] = c[1]; c[1] = f; }
            x.blk = c[0];
            if (asg[c[0]] > 0) { w->a[j++] = x; continue; }
            int k = 2; while (k < len && asg[c[k]] < 0) k++;
            if (k < len) { c[1] = c[k]; c[k] = f; watch(c[1], x.id, c[0]); w = &wl[f]; continue; }
            w->a[j++] = x;
            if (asg[c[0]] < 0) { while (i < n) w->a[j++] = w->a[i++]; w->n = j; return 1; }
            put(c[0]);
        }
        w->n = j;
    }
    return 0;
}
static void rehash(void) { int m = tabm ? 2 * tabm : 1 << 20; tab = realloc(tab, m * sizeof(int)); tabm = m; for (int i = 0; i < m; i++) tab[i] = -1; for (int i = 0; i < cn; i++) if (cs[i].off >= 0) { int h = cs[i].key & (m - 1); cs[i].next = tab[h]; tab[h] = i; } }
static void compact(void) {                            /* renumber live clauses, rebuild watches */
    int j = 0; long p = 0; 
    for (int i = 0; i < cn; i++) if (cs[i].off >= 0) { memmove(pool + p, pool + cs[i].off, cs[i].len * sizeof(int)); cs[j] = cs[i]; cs[j].off = p; p += cs[i].len; j++; }
    cn = j; pn = p; dead = 0;
    for (int l = -nvar; l <= nvar; l++) wl[l].n = 0;
    for (int i = 0; i < cn; i++) { int *c = pool + cs[i].off; watch(c[0], i, c[1]); watch(c[1], i, c[0]); }
    for (int i = 0; i < tabm; i++) tab[i] = -1;
    for (int i = 0; i < cn; i++) { int h = cs[i].key & (tabm - 1); cs[i].next = tab[h]; tab[h] = i; }
}
static void add(int *l, int n) {                       /* persistent trail is fully propagated here */
    if (refuted) return;
    if (n == 0) { refuted = 1; return; }
    if (n == 1) { if (asg[l[0]] < 0) refuted = 1; else if (!asg[l[0]]) { put(l[0]); if (propagate()) refuted = 1; } return; }
    if (cn == cm) { cm = cm ? 2 * cm : 1 << 18; cs = realloc(cs, cm * sizeof(Cls)); }
    if (pn + n > pm) { pm = 2 * (pn + n) + (1 << 20); pool = realloc(pool, pm * sizeof(int)); }
    if (cn >= tabm / 2) rehash();
    int *c = pool + pn; memcpy(c, l, n * sizeof(int));
    for (int a = 0; a < 2; a++) for (int k = a; k < n; k++) if (asg[c[k]] >= 0) { int t = c[a]; c[a] = c[k]; c[k] = t; break; }
    int id = cn++; cs[id].off = pn; cs[id].len = n; cs[id].key = keyof(l, n); pn += n;
    int h = cs[id].key & (tabm - 1); cs[id].next = tab[h]; tab[h] = id;
    watch(c[0], id, c[1]); watch(c[1], id, c[0]);
    if (asg[c[0]] < 0) refuted = 1;
    else if (asg[c[1]] < 0 && !asg[c[0]]) { put(c[0]); if (propagate()) refuted = 1; }
}
static int cmpi(const void *a, const void *b) { return *(int *)a < *(int *)b ? -1 : *(int *)a > *(int *)b; }
static void del(int *l, int n) {
    if (n < 2) return;
    static int *s1, *s2; static int m; if (n > m) { m = 2 * n; s1 = realloc(s1, m * 4); s2 = realloc(s2, m * 4); }
    uint64_t k = keyof(l, n); int h = k & (tabm - 1), *p = &tab[h];
    for (; *p >= 0; p = &cs[*p].next) if (cs[*p].key == k && cs[*p].len == n && cs[*p].off >= 0) {
        memcpy(s1, l, n * 4); memcpy(s2, pool + cs[*p].off, n * 4); qsort(s1, n, 4, cmpi); qsort(s2, n, 4, cmpi);
        if (!memcmp(s1, s2, n * 4)) { int id = *p; *p = cs[id].next; cs[id].off = -1; dead += n; dels++; if (dead > pn / 2 && dead > 1 << 20) compact(); return; }
    }
    miss++;
}
static int implied(int *l, int n) {
    if (refuted) return 1;
    int t = top, r = 0;
    for (int i = 0; i < n && !r; i++) { if (asg[l[i]] > 0) r = 1; else if (!asg[l[i]]) put(-l[i]); }
    if (!r) r = propagate();
    back(t); return r;
}
static FILE *in; static int gettok(int *isdel, int *x) {   /* 0 eof, 1 number, 2 'd' */
    int c = getc_unlocked(in); while (c == ' ' || c == '\n' || c == '\t' || c == '\r') c = getc_unlocked(in);
    if (c == EOF) return 0; if (c == 'd') return 2; int neg = 0, v = 0; if (c == '-') { neg = 1; c = getc_unlocked(in); }
    if (c < '0' || c > '9') { printf("FAILED: syntax\n"); exit(1); }
    while (c >= '0' && c <= '9') { v = 10 * v + c - '0'; c = getc_unlocked(in); } *x = neg ? -v : v; return 1; }
int main(int ac, char **av) {
    if (ac < 3) return 2;
    in = fopen(av[1], "r"); if (!in) { perror("cnf"); return 2; } char ln[1 << 16]; int nc = 0;
    while (fgets(ln, sizeof ln, in)) if (ln[0] == 'p') { sscanf(ln, "p cnf %d %d", &nvar, &nc); break; }
    asg_ = calloc(2 * nvar + 1, 1); asg = asg_ + nvar; wl_ = calloc(2 * nvar + 1, sizeof(List)); wl = wl_ + nvar; stk = malloc((nvar + 1) * 4); rehash();
    int *b = NULL, n = 0, m = 0, x, nr = 0, *seen = calloc(2 * nvar + 1, 4), st = 0, tk;
    #define GROW if (n == m) { m = m ? 2 * m : 64; b = realloc(b, m * 4); }
    while ((tk = gettok(0, &x)) == 1) {
        if (x) { if (abs(x) > nvar) return 2; GROW b[n++] = x; continue; }
        st++; int k = 0, taut = 0; for (int i = 0; i < n; i++) { if (seen[b[i] + nvar] == st) continue; if (seen[-b[i] + nvar] == st) taut = 1; seen[b[i] + nvar] = st; b[k++] = b[i]; }
        if (!taut) add(b, k); n = 0; nr++;
    }
    fclose(in); if (nr != nc) { printf("FAILED: clause count %d vs header %d\n", nr, nc); return 1; }
    if (ac > 3) { char *q = av[3], *e; for (;;) { long y = strtol(q, &e, 10); if (e == q) break; q = e; if (y) { int l = y; add(&l, 1); } } }
    in = strcmp(av[2], "-") ? fopen(av[2], "r") : stdin; if (!in) { perror("proof"); return 2; } setvbuf(in, malloc(1 << 22), _IOFBF, 1 << 22);
    n = 0; int d = 0;
    while ((tk = gettok(0, &x))) {
        if (tk == 2) { d = 1; continue; }
        if (x) { if (abs(x) > nvar) { printf("FAILED: unknown variable\n"); return 1; } GROW b[n++] = x; continue; }
        if (d) del(b, n); else { if (!implied(b, n)) { printf("FAILED at lemma %ld\n", lemmas + 1); return 1; } lemmas++; add(b, n); }
        n = 0; d = 0;
    }
    if (!refuted) { printf("FAILED: no refutation\n"); return 1; }
    printf("VERIFIED lemmas=%ld deletions=%ld unmatched=%ld\n", lemmas, dels, miss); return 0;
}
