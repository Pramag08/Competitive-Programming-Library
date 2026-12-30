tuple<int, int, int, vector<int>> tree_diameter(const vector<vector<int>>& g) {
    int n = g.size();
    auto bfs = [&](int s) {
        vector<int> d(n, -1), p(n, -1);
        queue<int> q;
        q.push(s);
        d[s] = 0;
        int far = s;
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            if (d[u] > d[far]) far = u;
            for (int v : g[u]) if (d[v] == -1) {
                d[v] = d[u] + 1;
                p[v] = u;
                q.push(v);
            }
        }
        return tuple<int, int, vector<int>>{far, d[far], move(p)};
    };

    auto [a, ign, p0] = bfs(0);
    auto [b, len, p] = bfs(a);

    vector<int> path;
    path.reserve(len + 1);
    for (int v = b; v != -1; v = p[v]) path.push_back(v);

    vector<int> centers = {path[len / 2]};
    if (len % 2 == 1) centers.push_back(path[len / 2 + 1]);

    return {a, b, len, centers};
}
